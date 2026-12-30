module

public import Lift30.Background.Orders.TorsionSquare

/-!
# The exceptional sign translates of the double fan
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {p q t w : ℂ} {h : ℕ}

theorem rel_iff (ht : ‖t‖ = 1) (hw : ‖w‖ = 1) (hp : ‖p‖ ≠ 1) (hq : ‖q‖ ≠ 1) :
    rel p q t w ↔ fan p t = fan q w := by
  obtain ⟨hd,he⟩ := fan_value ht hp
  obtain ⟨hd',he'⟩ := fan_value hw hq
  unfold rel
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero hd hd')
    linear_combination (1-conj q*w)*he - (1-conj p*t)*he' - h
  intro h
  rw [h] at he
  linear_combination (1-conj q*w)*he - (1-conj p*t)*he'

theorem diameter (hi : Set.InjOn x ↑T) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hx : ∀ i ∈ T, ‖x i‖ = 1) (he : ∀ i ∈ T, fan p (-x i) = fan p (x i)) :
    T.card ≤ 2 := by
  by_contra! hc
  have h (i) (h : i ∈ T) : conj p*x i^2+0*x i+(-p) = 0 := by
    have h₁ := (fan_value (hx i h) ho).2
    have h₂ := (fan_value (show ‖-x i‖ = 1 by rw [norm_neg,hx i h]) ho).2
    rw [he i h] at h₂
    apply mul_left_cancel₀ (unit_ne (hx i h))
    rw [mul_zero]
    linear_combination ((1-conj p*x i)*h₂-(1+conj p*x i)*h₁)/2
  obtain ⟨i,hi',j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hc
  have hv := Grid.quadratic_vanish (fun e => hij (hi hi' hj e))
    (fun e => hik (hi hi' hk e)) (fun e => hjk (hi hj hk e)) (h i hi') (h j hj) (h k hk)
  exact hp (neg_eq_zero.mp hv.2.2)

theorem Sample.units (a : Sample T x y p q h) (i) (hi : i ∈ T) :
    ‖x i‖ = 1 ∧ ‖y i‖ = 1 := ⟨a.arc.left i hi,a.arc.right i hi⟩

theorem Sample.fans (a : Sample T x y p q h) (i) (hi : i ∈ T) :
    fan p (x i) = fan q (y i) :=
  (rel_iff (a.units i hi).1 (a.units i hi).2 a.off a.off').mp (a.eqn i hi)

open DoubleFan Polynomial Grid

theorem Sample.neg (a : Sample T x y p q h)
    (hg : ∀ i ∈ T, fan p (-x i) = fan q (-y i)) : T.card ≤ 4 := by
  let f := fun i => y i / x i
  have hr (i) (hi : i ∈ T) : y i = f i * x i :=
    (div_mul_cancel₀ _ (unit_ne (a.units i hi).1)).symm
  have he (i) (hi : i ∈ T) : Eqn p q 1 1 (f i) (x i) :=
    fan_eqn (unit_ne (a.units i hi).1) (by rw [one_mul,(a.units i hi).1])
      (by rw [one_mul,(a.units i hi).2]) a.off a.off' (by simpa using a.fans i hi) (hr i hi)
  have hl : (T.image f).card ≤ 2 := by
    by_contra! hc
    have hv (r) (h : r ∈ T.image f) : (-1 : ℂ)*r^2+(p*conj q-q*conj p)*r+1 = 0 := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy⟩ := a.units i hi
      have h₁ := a.eqn i hi
      have h₂ := (rel_iff (by rw [norm_neg,hx]) (by rw [norm_neg,hy]) a.off a.off').mpr (hg i hi)
      unfold rel at h₁ h₂
      rw [hr i hi] at h₁ h₂
      apply mul_left_cancel₀ (pow_ne_zero 2 (unit_ne hx))
      rw [mul_zero]
      linear_combination -(h₁+h₂)/2
    obtain ⟨s,hs,t,ht,r,hr,hst,hsr,htr⟩ := two_lt_card.mp hc
    exact neg_ne_zero.mpr one_ne_zero (quadratic_vanish hst hsr htr (hv _ hs) (hv _ ht) (hv _ hr)).1
  refine le_trans (card_le_mul_card_image (f := f) T 2 ?_) (by omega)
  intro r hr'
  by_contra! hc
  obtain ⟨i,hi',j,hj',k,hk',hij,hik,hjk⟩ := two_lt_card.mp hc
  have hi := a.fst
  have hn := mt sq_eq_sq_iff_eq_or_eq_neg.mpr a.ne
  have hij' : ∀ a ∈ T.filter (fun i => f i = r), ∀ b ∈ T.filter (fun i => f i = r),
      a ≠ b → x a ≠ x b := by
    intro a ha b hb hn hab
    obtain ⟨ha,_⟩ := mem_filter.mp ha
    obtain ⟨hb,_⟩ := mem_filter.mp hb
    exact hn (hi ha hb hab)
  have eqn : ∀ i ∈ T.filter (fun i => f i = r), Eqn p q 1 1 r (x i) := by
    intro i hi
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    exact hri ▸ he i hi
  obtain ⟨_,hb,hd⟩ := quadratic_vanish (hij' _ hi' _ hj' hij) (hij' _ hi' _ hk' hik)
    (hij' _ hj' _ hk' hjk) (eqn i hi') (eqn j hj') (eqn k hk')
  obtain ⟨hi,hi''⟩ := mem_filter.mp hi'
  exact not_identical a.off' (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)) hb hd (by rw [← hi'']; unfold f; rw [norm_div,
    (a.units _ hi).1,(a.units _ hi).2,div_one])

theorem Sample.bound (a : Sample T x y p q h) : T.card ≤ 56 := by
  classical
  by_cases hn : Splits p q
  · exact (a.two_graphs hn).trans (by decide)
  let A := T.filter (fun i => fan p (-x i) = fan p (x i))
  let B := T.filter (fun i => fan q (-y i) = fan q (y i))
  let C := T.filter (fun i => fan p (-x i) = fan q (-y i))
  have ha := a.sub (show A ⊆ T from filter_subset ..)
  have hb := a.sub (show B ⊆ T from filter_subset ..)
  have hc := a.sub (show C ⊆ T from filter_subset ..)
  have h₁ := diameter ha.fst a.nz a.off (fun i h => (ha.units i h).1)
    (fun i h => (mem_filter.mp h).2)
  have h₂ := diameter hb.snd a.nz' a.off' (fun i h => (hb.units i h).2)
    (fun i h => (mem_filter.mp h).2)
  have h₃ := hc.neg (fun i h => (mem_filter.mp h).2)
  have hl : (A ∪ B ∪ C).card ≤ 8 := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega
  let U := T \ (A ∪ B ∪ C)
  have b := a.sub (show U ⊆ T from sdiff_subset)
  have hu : U.card ≤ 4*12 := by
    obtain ⟨u,v,hu,hv,hs⟩ := b.arc.scales
    apply Moves.bound (Sample.moves b hn) _ a.pos hu hv hs
    intro i hi s t hs ht hg
    have h := b.fans i hi
    obtain ⟨hx,hy⟩ := b.units i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [one_mul,neg_one_mul] at hg
    · exact ⟨rfl,rfl⟩
    all_goals apply False.elim;apply hni
    · have hv := (rel_iff hx (by rw [norm_neg,hy]) a.off a.off').mp hg
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hv.symm.trans h⟩))
    · have hv := (rel_iff (by rw [norm_neg,hx]) hy a.off a.off').mp hg
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hv.trans h.symm⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi,
      (rel_iff (by rw [norm_neg,hx]) (by rw [norm_neg,hy]) a.off a.off').mp hg⟩)
  have hsub : A ∪ B ∪ C ⊆ T := union_subset (union_subset (filter_subset ..) (filter_subset ..))
    (filter_subset ..)
  unfold U at hu
  rw [card_sdiff_of_subset hsub] at hu
  omega

end Torsion

end Directions
