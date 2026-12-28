module

public import Directions.Conic.WireLanes

/-!
# No outside point in the projected interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


variable {Q : ℕ → ℂ} {rev : Bool} {z₀ : ℤ}

namespace Regular
variable (hP : Regular P)
include hP

theorem lane_inj (i : ℕ) (rev : Bool) : Set.InjOn (lane P i rev) ↑P := by
  intro x hx y hy he
  apply hP.place_inj _ hx hy
  cases rev <;> simpa [lane] using he

theorem lane_lt (h : Edge P i p q) (hx : x∈P) (hy : y∈P)
    (hl : beam P i rev x < beam P i rev y) : lane P i rev x < lane P i rev y := by
  cases rev <;> simp only [lane,beam,Bool.false_eq_true,ite_true,ite_false,neg_lt_neg_iff] at *
  · exact hP.between h hx hy hl
  exact hP.between h hy hx hl

theorem lane_apart (h : Edge P i p q) (hx : x∈P) (hp : x≠p) (hq : x≠q) :
    beam P i rev x ≠ beam P i rev p := by
  cases rev <;> simpa [beam] using hP.apart h hx hp hq

theorem rises (h : Lanes P X i rev Q z₀) : Asc (beam P i rev ∘ Q) := by
  intro j hj
  have h₀ := h.pair j (by omega)
  have h₁ := h.pair (j+1) (by omega)
  have ha := h.rank j (by omega)
  have hb := h.rank (j+1) (by omega)
  have hc := h.mate j (by omega)
  have hq : Q (j+1)≠Q j := fun e => by rw [e] at hb;omega
  have hr : Q (j+1)≠next P i (Q j) := fun e => by rw [e] at hb;omega
  exact sub_pos.mpr (lt_of_not_ge fun he =>
    (show lane P i rev (Q (j+1)) < lane P i rev (Q j) from
      hP.lane_lt h₀ h₁.fst h₀.fst (lt_of_le_of_ne he (hP.lane_apart h₀ h₁.fst hq hr))).not_ge
        (by omega))

theorem filled (h : Lanes P X i rev Q z₀) : Strip P X (beam P i rev) Q := by
  refine ⟨hP.rises h,?_⟩
  intro x hx h₀ h₁
  by_contra hn
  have he (j) (hj : j≤15) : x ≠ Q j ∧ x ≠ next P i (Q j) :=
    ⟨fun e => hn (e ▸ h.first _ hj),fun e => hn (e ▸ h.second _ hj)⟩
  have hl := h.pair 0 (by decide)
  have hu := h.pair 15 le_rfl
  have hf := hP.lane_lt hl hl.fst hx (lt_of_le_of_ne h₀
    (hP.lane_apart hl hx (he 0 (by decide)).1 (he 0 (by decide)).2).symm)
  have hg := hP.lane_lt hu hx hu.fst (lt_of_le_of_ne h₁
    (hP.lane_apart hu hx (he 15 le_rfl).1 (he 15 le_rfl).2))
  rw [h.rank 0 (by decide)] at hf
  rw [h.rank 15 le_rfl] at hg
  let j := (lane P i rev x-z₀+1).toNat/2
  have hj : j≤15 := by unfold j;omega
  have hh := h.pair _ hj
  have ha : lane P i rev x≠lane P i rev (Q j) :=
    fun e => (he _ hj).1 (hP.lane_inj _ _ hx hh.fst e)
  have hb : lane P i rev x≠lane P i rev (next P i (Q j)) :=
    fun e => (he _ hj).2 (hP.lane_inj _ _ hx hh.snd e)
  rw [h.rank _ hj] at ha
  rw [h.mate _ hj] at hb
  unfold j at ha hb
  omega

theorem strip (h : Intact P s 17 p) (ht : Tied P s p X) :
    ∃ rev, Strip P X (beam P (s+16) rev) (route P s p) := by
  obtain ⟨rev,_,he⟩ := hP.lanes h ht
  exact ⟨rev,hP.filled he⟩

end Regular

end Wiring

end Directions
