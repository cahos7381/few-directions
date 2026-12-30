module

public import Lift30.Background.Structure.BorderTypeCount

/-!
# Affine classes, symmetries and a test for any given representative
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Margin
open Real (pi)

/-- Complete parameter ambiguity, with the sign precisely when four divides n. -/
theorem jamison_shift_class {w : ℂ} (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤k)
    (hv : Distinct (w^2) (2*k)) (hd : Distinct (g^2) (2*k)) :
    affineClass (staggered w k)=affineClass (staggered g k) ↔
      w=g ∨ w=g⁻¹ ∨ (Even k ∧ (w= -g ∨ w= -(g⁻¹))) :=
  staggered_class hw hg hq hv hd

theorem jamison_missing_class {w : ℂ} (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤k)
    (hv : Distinct w (4*k+1)) (hd : Distinct g (4*k+1)) :
    affineClass (punctured w k)=affineClass (punctured g k) ↔ w.re=g.re :=
  (punctured_class hw hg hq hv hd).trans (cos_iff hw hg).symm

/-- The following two criteria do not require choosing another parameter. -/
theorem jamison_shift_angles (hg : ‖g‖=1) (hq : 3≤k) (hd : Distinct (g^2) (2*k)) :
    (∃ F : PlaneMap, Set.InjOn Complex.re ↑((staggered g k).image F) ∧
        vacancies ((staggered g k).image F) 0=2) ↔
      (k:ℝ)*|g.arg|<pi ∨ (Even k ∧ (k:ℝ)*|(-g).arg|<pi) :=
  (jamison_pair_first (staggered_unit hg) (by rw [staggered_count hg hq hd];omega)).symm.trans
    (even_attained hg hq hd)

theorem jamison_missing_angles (hg : ‖g‖=1) (hq : 3≤k) (hd : Distinct g (4*k+1)) :
    (∃ F : PlaneMap, Set.InjOn Complex.re ↑((punctured g k).image F) ∧
        vacancies ((punctured g k).image F) 0=2) ↔
      ((2*k+1:ℕ):ℝ)*(pi-|g.arg|)<pi :=
  (jamison_pair_first (punctured_unit hg) (by rw [missing_count hg (by omega) hd];omega)).symm.trans
    (odd_attained hg hq hd)

theorem jamison_border_symmetries (hn : 6≤P.card) (ho : Shifted P ∨ Missing P) :
    (automorphisms P).ncard=if Even P.card then 2 else 1 := by
  rcases ho with h|h
  · rw [h.aut hn,ite_eq_left]
    obtain ⟨_,_,q,hq,-⟩ := h
    exact ⟨q,by omega⟩
  rw [h.aut hn,ite_eq_right]
  obtain ⟨_,_,q,hq,-⟩ := h
  exact Nat.not_even_iff_odd.mpr ⟨q,by omega⟩

end Directions
