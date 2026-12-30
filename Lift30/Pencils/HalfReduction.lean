/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSeparated
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Residue-field tests for finite torsion rows
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

open IsLocalRing

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {x y : ℂ}

abbrev κ (v : Valuation ℂ Γ) := ResidueField v.valuationSubring

def red (v : Valuation ℂ Γ) (x : ℂ) : κ v :=
  if h : v x≤1 then residue v.valuationSubring ⟨x,h⟩ else 0

theorem red_def (hx : v x≤1) : red v x=residue v.valuationSubring ⟨x,hx⟩ :=
  dite_eq_left hx

theorem red_eq (hx : v x≤1) (hy : v y≤1) : red v x=red v y ↔ v (x-y)<1 := by
  rw [red_def hx,red_def hy,←sub_eq_zero,←map_sub,residue_eq_zero_iff,v.mem_maximalIdeal_iff]
  rfl

theorem red_unit (hx : v x=1) : red v x≠0 := by
  rw [red_def hx.le,ne_eq,residue_eq_zero_iff,v.mem_maximalIdeal_iff]
  exact (not_lt_of_ge hx.ge)

@[simp] theorem red_one (v : Valuation ℂ Γ) : red v 1=1 := by
  rw [red_def (map_one v).le];exact map_one _

theorem red_neg (hx : v x≤1) : red v (-x)= -red v x := by
  rw [red_def (by rw [v.map_neg];exact hx),red_def hx]
  exact map_neg (residue v.valuationSubring) ⟨x,hx⟩

theorem red_mul (hx : v x≤1) (hy : v y≤1) : red v (x*y)=red v x*red v y := by
  rw [red_def (by rw [map_mul];exact (mul_le_mul' hx hy).trans_eq (one_mul _)),
    red_def hx,red_def hy]
  exact map_mul (residue v.valuationSubring) ⟨x,hx⟩ ⟨y,hy⟩

theorem red_div (hx : v x=1) (hy : v y=1) : red v (x/y)=red v x/red v y := by
  have hn : y≠0 := fun h => by rw [h,map_zero] at hy;exact zero_ne_one hy
  apply (eq_div_iff (red_unit hy)).mpr
  rw [←red_mul (by rw [map_div₀,hx,hy,div_one]) hy.le,div_mul_cancel₀ _ hn]

theorem red_pow (hx : v x=1) (n : ℕ) : red v (x^n)=red v x^n := by
  rw [red_def (by rw [map_pow,hx,one_pow]),red_def hx.le]
  exact map_pow (residue v.valuationSubring) ⟨x,hx.le⟩ n

theorem odd_char (hv : v 2=1) : (2 : κ v)≠0 := by
  have h := red_unit hv
  rw [red_def hv.le] at h
  change residue v.valuationSubring 2≠0 at h
  rwa [map_ofNat] at h

end Residue
end HalfFan

end Directions.BandGap.Lift

