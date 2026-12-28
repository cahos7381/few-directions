module

public import Directions.Conic.WireLong

/-!
# Positive gaps and a filled strip on every internal window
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

variable {L : ℂ → ℝ} {Q : ℕ → ℂ} {rev : Bool} {z₀ : ℤ}

def Flood (P X : Finset ℂ) (L : ℂ → ℝ) (Q : ℕ → ℂ) (n : ℕ) :=
  (∀ i<n, 0<dif (L ∘ Q) i) ∧ ∀ x∈P, L (Q 0) ≤ L x → L x ≤ L (Q n) → x∈X

theorem Flood.mono (h : Flood P X L Q n) (hi : i≤j) (hj : j≤n) : L (Q i)≤L (Q j) := by
  induction hi with
  | refl => exact le_rfl
  | @step j _ ih => exact (ih (by omega)).trans (sub_pos.mp (h.1 j hj)).le

theorem Flood.localize (h : Flood P X L Q n) (hi : i+193≤n) :
    Climbs (L ∘ win Q i) ∧ Fills P X (win Q i) L := by
  refine ⟨?_,fun z hz hl hh =>
    h.2 z hz ((h.mono (Nat.zero_le (i+0)) (by omega)).trans hl)
      (hh.trans (h.mono hi le_rfl))⟩
  intro j hj
  change 0<dif (win (L ∘ Q) i) j
  rw [win_dif]
  exact h.1 _ (by omega)

namespace Regular
variable (hP : Regular P)
include hP
theorem long_rises (h : WideLanes n P X i rev Q z₀) : ∀ j<n, 0<dif (beam P i rev ∘ Q) j := by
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

theorem long_filled (h : WideLanes n P X i rev Q z₀) : Flood P X (beam P i rev) Q n := by
  refine ⟨hP.long_rises h,?_⟩
  intro x hx h₀ h₁
  by_contra hn
  have he (j) (hj : j≤n) : x ≠ Q j ∧ x ≠ next P i (Q j) :=
    ⟨fun e => hn (e ▸ h.first _ hj),fun e => hn (e ▸ h.second _ hj)⟩
  have hl := h.pair 0 (by omega)
  have hu := h.pair n le_rfl
  have hf := hP.lane_lt hl hl.fst hx (lt_of_le_of_ne h₀
    (hP.lane_apart hl hx (he 0 (by omega)).1 (he 0 (by omega)).2).symm)
  have hg := hP.lane_lt hu hx hu.fst (lt_of_le_of_ne h₁
    (hP.lane_apart hu hx (he n le_rfl).1 (he n le_rfl).2))
  rw [h.rank 0 (by omega)] at hf
  rw [h.rank n le_rfl] at hg
  let j := (lane P i rev x-z₀+1).toNat/2
  have hj : j≤n := by unfold j;omega
  have hh := h.pair _ hj
  have ha : lane P i rev x≠lane P i rev (Q j) :=
    fun e => (he _ hj).1 (hP.lane_inj _ _ hx hh.fst e)
  have hb : lane P i rev x≠lane P i rev (next P i (Q j)) :=
    fun e => (he _ hj).2 (hP.lane_inj _ _ hx hh.snd e)
  rw [h.rank _ hj] at ha
  rw [h.mate _ hj] at hb
  unfold j at ha hb
  omega


theorem flood (h : Secure P s n p) (ht : Tied P s p X) :
    ∃ α β : ℝ, β≠0 ∧ Flood P X (proj α β) (route P s p) n := by
  obtain ⟨rev,z,hz⟩ := hP.long_lanes h ht
  have hf := hP.long_filled hz
  cases rev
  · have he : beam P (s+n+1) false=proj (-tilt P (s+n+1)) 1 := by
      ext x
      simp only [beam,level,proj,Bool.false_eq_true,ite_false]
      ring
    exact ⟨_,_,one_ne_zero,he ▸ hf⟩
  have he : beam P (s+n+1) true=proj (tilt P (s+n+1)) (-1) := by
    ext x
    simp only [beam,level,proj,ite_true]
    ring
  exact ⟨_,_,neg_ne_zero.mpr one_ne_zero,he ▸ hf⟩

end Regular

end Wiring

end Directions
