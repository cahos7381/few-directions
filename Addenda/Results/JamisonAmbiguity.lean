module

public import Addenda.Configurations.Bands28Direction

/-!
# Extremal ambiguity of a prescribed direction set

Directions are represented by their doubled angles. Two samples are counted
once if they are equivalent by an invertible real affine transformation.
-/

@[expose] public section

noncomputable section
open Finset Complex

namespace Directions

open scoped Classical Pointwise
open Phase Corona Bands
variable {D T : Finset ℂ} {h k m n : ℕ}

/-- Finite even for samples with an interior point. -/
theorem jamison_direction_fibre_finite (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=m*h) (hm' : 0<m) (hn : large n m) (hw : m*h+7≤2*n) :
    (realizations D n).Finite :=
  direction_finite hd hh he hm hm' hn hw

/-- The extremal template is 2kh equally spaced directions with one orbit
of h equally spaced directions removed. -/
theorem jamison_direction_ambiguity (hh : 0<h) (hk : 3≤k)
    (hn : large n (2*k-1)) (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    IsGreatest {m | ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧
      (realizations D n).ncard=m} (realizations (grid k h) n).ncard := by
  obtain ⟨hu,he,hc⟩ := grid_info (by omega : 0<k) hh
  refine ⟨⟨_,hu,he,hc,rfl⟩,?_⟩
  rintro _ ⟨D,hd,ht,hm,rfl⟩
  exact (direction_max hd hh ht hm hk hn hw hl).1

theorem jamison_direction_unique (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=(2*k-1)*h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    (realizations D n).ncard=(realizations (grid k h) n).ncard ↔ GridForm D k h :=
  (direction_max hd hh he hm hk hn hw hl).2

theorem jamison_direction_gap (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=(2*k-1)*h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) (hs : ¬GridForm D k h) :
    (realizations D n).ncard * 2^(k-k/3-9) < (realizations (grid k h) n).ncard :=
  direction_gap hd hh he hm hk hn hw hl hs

/-- Standalone critical-square-root theorem for arbitrary finite subsets
of the circle. No assumption on the subgroup they generate. -/
theorem jamison_critical_square_roots (ht : UnitSet T) (hr : RigidChoice T)
    (hk : 2*k=T.card+1) (hk' : 3≤k) :
    let M := (∑ e∈k.divisors, ArithmeticFunction.moebius e * 2^(k/e)).toNat
    (catalogue T).card≤M ∧ ((catalogue T).card=M ↔ Punctured T k) :=
  Critical.optimum ht hr hk hk'

end Directions
