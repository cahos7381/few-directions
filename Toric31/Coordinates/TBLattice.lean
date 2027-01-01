/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.TBMono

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

/-- The full exponent lattice of common powers of elements in the group. -/
def lattice (L : Finset ℂ) (hi : AlgebraicIndependent ℚ g) (m : ℕ) :
    Submodule ℤ (Grid d) where
  carrier := {a | ∃ x ∈ generated L, x ^ m = mono g a}
  zero_mem' := ⟨1,one_mem _,by rw [mono_zero,one_pow]⟩
  add_mem' := by
    rintro a b ⟨x,hx,hax⟩ ⟨y,hy,hby⟩
    exact ⟨x*y,mul_mem hx hy,by rw [mul_pow,hax,hby,mono_add hi]⟩
  smul_mem' := by
    rintro z a ⟨x,hx,hax⟩
    refine ⟨x^z,zpow_mem hx z,?_⟩
    rw [mono_zsmul,←hax,←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]

theorem scale_mem (hi : AlgebraicIndependent ℚ g) (hg : ∀ i, g i ∈ L) (a : Grid d) :
    m • a ∈ lattice L hi m :=
  ⟨mono g a,mono_mem (fun i => gen (hg i)) a,(mono_nsmul g a m).symm⟩

theorem rank (hi : AlgebraicIndependent ℚ g) (hg : ∀ i, g i ∈ L) (hm : 0<m) :
    Module.finrank ℤ (lattice L hi m) = d := by
  let F := DistribSMul.toLinearMap ℤ (Grid d) m
  have hfin : Module.finrank ℤ (Grid d) = d := by rw [Module.finrank_pi,Fintype.card_fin]
  refine le_antisymm ((lattice L hi m).finrank_le.trans_eq hfin) ?_
  have hinj : Function.Injective F := by
    intro x y hxy
    funext i
    change m • x = m • y at hxy
    have hh := congrFun hxy i
    simp only [Pi.smul_apply,nsmul_eq_mul] at hh
    exact mul_left_cancel₀ (by positivity : (m:ℤ)≠0) hh
  have hr : LinearMap.range F ≤ lattice L hi m := by
    rintro _ ⟨a,rfl⟩
    exact scale_mem hi hg a
  exact ((F.finrank_range_of_inj hinj).trans hfin).symm.le.trans (Submodule.finrank_mono hr)

theorem equiv (hi : AlgebraicIndependent ℚ g) (hg : ∀ i, g i ∈ L) (hm : 0<m) :
    Nonempty (Grid d ≃ₗ[ℤ] lattice L hi m) := by
  exact ⟨(Module.finBasisOfFinrankEq ℤ _ (rank hi hg hm)).equivFun.symm⟩

end Toric.Basis

end ComplexGap


end Directions.Critical
