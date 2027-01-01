/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoSupport

/-!
# Marked rows force close companion labels
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves

structure Scope (P : Finset ℂ) (G : Finset (ℂ × ℂ)) (i : ℕ) (r : ℤ) (N L b : ℕ) : Prop where
  regular : Rank.Projection.Clean P
  near : ∀ e ∈ G, Nearby P i r N e
  aligned : ∀ e ∈ G, ∀ f ∈ G, Aligned e f
  apart : ∀ e ∈ G, ∀ f ∈ G, e.1 ≠ f.2
  palette : Palette P i r N L b

theorem Scope.first_mem (h : Scope P G i r N L b) (hx : x ∈ G.image Prod.fst) : x ∈ P := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (mem_offDiag.mp (h.near _ he).edge).1

theorem Scope.ranked (h : Scope P G i r N L b) (hx : x ∈ G.image Prod.fst) :
    place P i x-r ∈ Tail.axis N := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (h.near _ he).left

theorem Scope.outer (h : Scope P G i r N L b) (he : e ∈ G) (hu : u ∈ G.image Prod.fst)
    (hn : e.1 ≠ u) : b < horizon P e u ∧ tick P e.1 u ≠ time P e := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
  have h₁ := h.palette.same (h.near _ he) (h.near _ hf) (h.aligned _ he _ hf) hn
  have h₂ := (h.near _ he).time
  unfold horizon delta time at *
  omega

theorem Scope.inner (h : Scope P G i r N L b) (he : e ∈ G) (hu : u ∈ G.image Prod.fst) :
    delta (time P e) (tick P u e.2) ≤ N+L := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
  have h₁ := h.palette.mixed (h.near _ hf) (h.near _ he) (h.aligned _ hf _ he)
  have h₂ := (h.near _ he).time
  unfold delta time at *
  omega

theorem Scope.horizon (h : Scope P G i r N L b)
    (he : e ∈ G) (hR : 0 < R) (hl : 2*N+L ≤ l)
    (hp : e ∉ packets P l l (R-1))
    (hU : U ⊆ G.image Prod.fst) (hc : 6 ≤ U.card) (hu : Collinear ℝ (U : Set ℂ))
    (hx : e.1 ∈ U) (hw : w ∈ U) (hne : e.1 ≠ w) :
    TwoObserver.horizon P e w ≤ R := by
  have h₁ := (h.near _ he).time
  have hs : U ⊆ P := fun _ hm => h.first_mem (hU hm)
  by_contra! hh
  apply hp
  refine mem_filter.mpr ⟨(h.near _ he).edge,U,hs,hc,?_,?_⟩
  · intro p h'
    have ht := h.inner he (hU h')
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (hU h')
    refine ⟨h.apart _ hf _ he,?_⟩
    unfold Close
    unfold time delta at ht
    omega
  intro p hp' y hy hne'
  refine ⟨?_,i,?_,?_⟩
  · rw [through_tick h.regular hs hu hx hw hne hp' hy hne']
    unfold TwoObserver.horizon delta at hh
    unfold Close
    omega
  · unfold delta at h₁
    unfold Close
    omega
  have h₂ := mem_Icc.mp (h.ranked (hU hp'))
  have h₃ := mem_Icc.mp (h.ranked (hU hy))
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem Scope.between (h : Scope P G i r N L b) (he : e ∈ G) (hf : f ∈ G) (hg : g ∈ G)
    (ho : (time P e < tick P f.1 e.2 ∧ tick P f.1 e.2 < tick P g.1 e.2) ∨
          (tick P g.1 e.2 < tick P f.1 e.2 ∧ tick P f.1 e.2 < time P e)) :
    |place P i f.1-place P i e.1| ≤ |place P i g.1-place P i e.1| := by
  have h₁ := h.palette.order (h.near _ he) (h.near _ hf) (h.near _ he)
    (h.aligned _ he _ he) (h.aligned _ hf _ he)
  have h₂ := h.palette.order (h.near _ hf) (h.near _ hg) (h.near _ he)
    (h.aligned _ hf _ he) (h.aligned _ hg _ he)
  have h₃ := h.palette.order (h.near _ hg) (h.near _ hf) (h.near _ he)
    (h.aligned _ hg _ he) (h.aligned _ hf _ he)
  have h₄ := h.palette.order (h.near _ hf) (h.near _ he) (h.near _ he)
    (h.aligned _ hf _ he) (h.aligned _ he _ he)
  have hu := le_abs_self (place P i g.1-place P i e.1)
  have hv := neg_le_abs (place P i g.1-place P i e.1)
  apply abs_le.mpr
  rcases ho with ht|ht
  · have ha := h₁ ht.1
    have hb := h₂ ht.2
    by_cases h₀ : e.1.re < e.2.re <;> simp only [h₀,↓reduceIte] at ha hb <;> omega
  have ha := h₃ ht.1
  have hb := h₄ ht.2
  by_cases h₀ : e.1.re < e.2.re <;> simp only [h₀,↓reduceIte] at ha hb <;> omega

theorem Scope.filled (h : Scope P G i r N L b) (he : e ∈ G) (hg : g ∈ G)
    (hm : |place P i g.1-place P i e.1| ≤ (↑m:ℤ)) (hs : 0 < S)
    (hp : Plentiful P G S (2*m+1) e) : delta (time P e) (tick P g.1 e.2) ≤ S := by
  by_contra! hh
  let up := decide (time P e < tick P g.1 e.2)
  have h₁ : (portion P G S e up).card ≤ (Tail.axis m).card := by
    apply card_le_card_of_injOn (fun f => place P i f.1-place P i e.1)
    · intro f hf
      obtain ⟨hf,hy,ht,hu⟩ := mem_filter.mp hf
      apply mem_Icc.mpr
      apply abs_le.mp
      apply le_trans _ hm
      apply h.between he hf hg
      have h₂ := same_block hs ht
      change (if up then time P e < time P f else time P f < time P e) at hu
      have heq : time P f = tick P f.1 e.2 := by rw [time,hy]
      unfold delta at hh h₂
      split at hu
      · rename_i hv
        have h₃ := of_decide_eq_true hv
        exact Or.inl ⟨by omega,by omega⟩
      rename_i hv
      have h₃ : ¬time P e < tick P g.1 e.2 := mt decide_eq_true hv
      exact Or.inr ⟨by omega,by omega⟩
    intro f hf f' hf' heq
    obtain ⟨hf,hy,_⟩ := mem_filter.mp hf
    obtain ⟨hf',hy',_⟩ := mem_filter.mp hf'
    exact Prod.ext (SpanCount.order_inj h.regular _ (mem_offDiag.mp (h.near _ hf).edge).1
      (mem_offDiag.mp (h.near _ hf').edge).1 (sub_left_inj.mp heq)) (hy.trans hy'.symm)
  rw [Tail.size_axis] at h₁
  exact (hp up).not_ge h₁

end Directions.BandGap.Lift.TwoObserver
