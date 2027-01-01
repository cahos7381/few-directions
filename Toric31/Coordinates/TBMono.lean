/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.TBPhase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Basis

open Label Shape
open scoped Pointwise

variable {d n m f : ℕ} {L : Finset ℂ} {g q : Fin d → ℂ}

theorem inj (hi : AlgebraicIndependent ℚ g) : Function.Injective (mono g) := by
  intro a b h
  let E : Finset (Grid d) := {a,b}
  have hu := Label.independent hi (u := fun i : E => i.val) Subtype.val_injective
  have he : (⟨a, by simp [E]⟩ : E)=⟨b, by simp [E]⟩ := hu.injective h
  exact congrArg Subtype.val he

theorem mono_zero (g : Fin d → ℂ) : mono g 0 = 1 := by simp [mono]

theorem mono_neg (g : Fin d → ℂ) (a : Grid d) : mono g (-a) = (mono g a)⁻¹ := by
  simp [mono,prod_inv_distrib]

theorem mono_zsmul (g : Fin d → ℂ) (a : Grid d) (z : ℤ) :
    mono g (z • a) = mono g a ^ z := by
  simp only [mono,Pi.smul_apply,zsmul_eq_mul,←prod_zpow]
  apply prod_congr rfl
  intro i _
  rw [←zpow_mul,mul_comm,Int.cast_id]

theorem mono_nsmul (g : Fin d → ℂ) (a : Grid d) (n : ℕ) :
    mono g (n • a) = mono g a ^ n := by
  simpa using mono_zsmul g a n

theorem mono_unit (hi : AlgebraicIndependent ℚ g) (i : Fin d) :
    mono g (unit i) = g i := by
  simpa only [zero_add,mono_zero,mul_one] using mono_step hi 0 i

theorem mono_sum (hi : AlgebraicIndependent ℚ g) (s : Finset (Fin d))
    (a : Fin d → Grid d) : mono g (∑ i∈s,a i) = ∏ i∈s,mono g (a i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,mono_zero]
  | @insert i s hs ih => rw [sum_insert hs,mono_add hi,ih,prod_insert hs]

theorem gen {x : ℂ} (hx : x∈L) : x∈generated L := Submonoid.subset_closure (.inl hx)

theorem mono_mem (hg : ∀ i, g i ∈ generated L) (a : Grid d) : mono g a ∈ generated L :=
  prod_mem (fun i _ => zpow_mem (hg i) _)

end Toric.Basis

end ComplexGap


end Directions.Critical
