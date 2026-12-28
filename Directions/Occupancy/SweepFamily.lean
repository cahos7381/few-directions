module

public import Directions.Occupancy.SweepChoice

/-!
# Indexing a weighted family of conic incidences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

open Corners

variable {O : Finset ℂ} {d r : α → ℕ} {q : α → Coeff} {A : α → Finset ℂ}

theorem schedule (hi : Set.InjOn re ↑O) : ∃ s : ℕ → ℂ, Monotone (fun i => (s i).re) ∧
    Set.InjOn s ↑(range O.card) ∧ (range O.card).image s = O := by
  obtain ⟨v,hv,h⟩ := rank_enum re hi
  let s := fun i => v (min i (O.card-1))
  have hs (i) (hi : i ∈ range O.card) : s i = v i := by
    unfold s
    rw [min_eq_left (show i ≤ O.card-1 by have := mem_range.mp hi;omega)]
  have hf : Set.InjOn s ↑(range O.card) := by
    intro i hi j hj he
    rw [hs i hi,hs j hj] at he
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · exact False.elim ((h _ _ h₁ (mem_range.mp hj)).ne (congrArg re he))
    · exact h₁
    exact False.elim ((h _ _ h₁ (mem_range.mp hi)).ne (congrArg re he.symm))
  refine ⟨s,?_,hf,eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
  · intro i j hij
    change (v (min i (O.card-1))).re ≤ (v (min j (O.card-1))).re
    rcases (min_le_min_right (O.card-1) hij).eq_or_lt with hh|hh
    · rw [hh]
    exact (h _ _ hh (by omega)).le
  · exact fun i hi => by rw [hs _ hi];exact hv _ (mem_range.mp hi)
  rw [card_image_of_injOn hf,card_range]

/-- Each event uses a nonzero quadratic and a prescribed subset of its zeros.
Different events can share a curve or even a line component. -/
structure Family (E : Finset α) (O : Finset ℂ) (q : α → Coeff) (A : α → Finset ℂ)
    (w d r : α → ℕ) (k : ℕ) : Prop where
  sep : Set.InjOn re ↑O
  nz : ∀ e ∈ E, q e ≠ 0
  sub : ∀ e ∈ E, A e ⊆ O
  zero : ∀ e ∈ E, ∀ p ∈ A e, eval p (q e) = 0
  width : ∀ e ∈ E, 0 < w e
  copies : ∀ e ∈ E, 0 < r e
  size : ∀ e ∈ E, d e ≤ w e
  power : ∀ e ∈ E, (d e)^5*r e ≤ (w e)^4
  five : ∀ e ∈ E, ∀ X ⊆ A e, X.card = 5 → (E.filter (fun f => X ⊆ A f)).card ≤ r e
  overlap : ∀ e ∈ E, 2*(∑ f ∈ E with 5 ≤ ((A e).filter fun p => eval p (q f) = 0).card, w f) ≤ k

namespace Family

variable (a : Family E O q A w d r k) {s : ℕ → ℂ} {g : α → Branch}

def sample (O : Finset ℂ) (A : α → Finset ℂ) (s : ℕ → ℂ) (g : α → Branch) (e : α) :=
  (range O.card).filter fun i => s i ∈ A e ∧ Equation.IsHit (g e) (s i)

def screen (E : Finset α) (w : α → ℕ) (s : ℕ → ℂ) (g : α → Branch) : Frame E :=
  ⟨w,fun e t => (g e).height (s t).re,fun t => Real.exp (s t).im⟩

include a in
theorem readings (hs : Set.InjOn s ↑(range O.card)) (g : α → Branch) :
    (screen E w s g).Readings (sample O A s g) d r O.card := by
  refine ⟨fun _ _ => filter_subset ..,fun _ _ _ ht => (mem_filter.mp ht).2.2,?_,
    a.width,a.copies,a.size,a.power⟩
  intro e he X hx hc
  have hh (f) (hf : X ⊆ sample O A s g f) : X.image s ⊆ A f :=
    image_subset_iff.mpr fun _ ht => (mem_filter.mp (hf ht)).2.1
  have hi := hs.mono (coe_subset.mpr (show X ⊆ range O.card from hx.trans (filter_subset ..)))
  apply le_trans _ (a.five _ he _ (hh _ hx) ((card_image_of_injOn hi).trans hc))
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨(mem_filter.mp hf).1,hh f (mem_filter.mp hf).2⟩

end Family


namespace Family

variable (a : Family E O q A w d r k) {s : ℕ → ℂ} {g : α → Branch}

include a in
theorem light (hs : Set.InjOn s ↑(range O.card))
    (hg : ∀ f ∈ E, ∀ p, Equation.IsHit (g f) p → eval p (q f) = 0) :
    (screen E w s g).LightOverlap (sample O A s g) k := by
  intro e he
  apply le_trans _ (a.overlap _ he)
  apply Nat.mul_le_mul_left
  change (∑ f ∈ _, w f) ≤ _
  apply sum_le_sum_of_subset
  intro f hf
  obtain ⟨hf,hm⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨hf,hm.trans ?_⟩
  let X := (sample O A s g e).filter (fun t => (screen E w s g).h f t = (screen E w s g).y t)
  have hi := hs.mono (coe_subset.mpr (show X ⊆ range O.card from (filter_subset ..).trans (filter_subset ..)))
  apply (card_image_of_injOn hi).symm.le.trans
  exact card_le_card (image_subset_iff.mpr fun t ht =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).2.1,hg _ hf _ (mem_filter.mp ht).2⟩)

include a in
theorem branch (hs : Set.InjOn s ↑(range O.card)) (ht : (range O.card).image s = O) :
    ∃ g, (screen E w s g).LightOverlap (sample O A s g) k ∧
      ∀ e ∈ E, (A e).card ≤ 2*(sample O A s g e).card+2 := by
  have hh (e) (he : e ∈ E) := Equation.select (a.nz e he)
    (a.sep.mono (coe_subset.mpr (a.sub e he))) (a.zero e he)
  let _ : Nonempty Branch := ⟨Equation.up 0⟩
  choose! g hg h using hh
  refine ⟨g,a.light hs hg,?_⟩
  intro e he
  have ho : (A e).filter (Equation.IsHit (g e)) ⊆ (sample O A s g e).image s := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have hu : p ∈ (range O.card).image s := ht.symm ▸ a.sub e he hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hp,hp'⟩,rfl⟩
  exact (h _ he).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((card_le_card ho).trans card_image_le)) _)

end Family


/-- Weighted incidence bound for a family of potentially coincident conics. -/
theorem Family.incidence {R : ℕ} (a : Family E O q A w d r (R^5)) (hr : 0 < R) :
    R^5*(∑ e ∈ E, d e * (A e).card) ≤
      74*O.card*R^9 + 12577*(∑ e ∈ E, w e)^2 + 161*R^10 := by
  obtain ⟨s,hx,hi,ht⟩ := schedule a.sep
  obtain ⟨g,hg,h⟩ := a.branch hi ht
  have hs : (Family.screen E w s g).Stable O.card 78 :=
    fun e _ f _ => (g e).stable (g f) hx _
  have hu := Frame.incidence (a.readings hi g) hs hr hg
  rw [show (Family.screen E w s g).mass = ∑ e ∈ E, w e from rfl] at hu
  have hl (e) (he : e ∈ E) : d e*(A e).card ≤
      2*(d e*(Family.sample O A s g e).card) + 2*w e := by
    linarith only [Nat.mul_le_mul_left (d e) (h _ he),a.size _ he]
  have hv := sum_le_sum hl
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hv
  have hw : 2*R^5*(∑ e ∈ E, w e) ≤ R^10+(∑ e ∈ E, w e)^2 := by
    generalize (∑ e ∈ E, w e) = W
    have : (2:ℝ)*R^5*W ≤ (R:ℝ)^10+(W:ℝ)^2 := by nlinarith [sq_nonneg ((R:ℝ)^5-W)]
    exact_mod_cast this
  linarith only [hu,hw,Nat.mul_le_mul_left (R^5) hv]

end Sweep

end Directions
