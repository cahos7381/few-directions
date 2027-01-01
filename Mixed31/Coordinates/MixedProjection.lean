/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedAxis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Projected exponent lattice after discarding the vertical coordinate. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

namespace SplitAxis

open Shape
variable {a u x : ℂ} {g : Fin d → ℂ}

open Toric.Basis

def projection (L : Finset ℂ) (ha : a≠0) (hi : AlgebraicIndependent ℚ g) (m : ℕ) :
    Submodule ℤ (Grid d) where
  carrier := {b | ∃ x∈generated L,∃ t : ℤ,x^m=a^t*mono g b}
  zero_mem' := ⟨1,one_mem _,0,by simp [mono_zero]⟩
  add_mem' := by
    rintro b c ⟨x,hx,s,he⟩ ⟨y,hy,t,hf⟩
    exact ⟨x*y,mul_mem hx hy,s+t,by rw [mul_pow,he,hf,zpow_add₀ ha,mono_add hi,mul_mul_mul_comm]⟩
  smul_mem' := by
    rintro z b ⟨x,hx,t,he⟩
    refine ⟨x^z,Toric.Basis.zpow_mem hx z,t*z,?_⟩
    rw [zpow_mul,mono_zsmul,←mul_zpow,←he,←zpow_natCast,←zpow_natCast,
      ←zpow_mul,←zpow_mul,mul_comm]

theorem projection_scale (ha : a≠0) (hi : AlgebraicIndependent ℚ g)
    (hg : ∀ i,g i∈generated L) (b : Grid d) :
    m • b∈projection L ha hi m :=
  ⟨mono g b,mono_mem hg b,0,by rw [zpow_zero,one_mul,mono_nsmul]⟩

theorem projected_rank (ha : a≠0) (hi : AlgebraicIndependent ℚ g) (hg : ∀ i, g i ∈ generated L) (hm : 0<m) :
    Module.finrank ℤ (projection L ha hi m) = d := by
  let F := DistribSMul.toLinearMap ℤ (Grid d) m
  have hfin : Module.finrank ℤ (Grid d) = d := by rw [Module.finrank_pi,Fintype.card_fin]
  refine le_antisymm ((projection L ha hi m).finrank_le.trans_eq hfin) ?_
  have hinj : Function.Injective F := by
    intro x y hxy
    funext i
    change m • x = m • y at hxy
    have hh := congrFun hxy i
    simp only [Pi.smul_apply,nsmul_eq_mul] at hh
    exact mul_left_cancel₀ (by positivity : (m:ℤ)≠0) hh
  have hr : LinearMap.range F ≤ projection L ha hi m := by
    rintro _ ⟨a,rfl⟩
    exact projection_scale ha hi hg a
  exact ((F.finrank_range_of_inj hinj).trans hfin).symm.le.trans (Submodule.finrank_mono hr)

theorem projected_equiv (ha : a≠0) (hi : AlgebraicIndependent ℚ g) (hg : ∀ i, g i ∈ generated L) (hm : 0<m) :
    Nonempty (Grid d ≃ₗ[ℤ] projection L ha hi m) := by
  exact ⟨(Module.finBasisOfFinrankEq ℤ _ (projected_rank ha hi hg hm)).equivFun.symm⟩

theorem lifted {s : Fin d → ℤ} (ha : a≠0) (hi : AlgebraicIndependent ℚ g)
    (E : Grid d →ₗ[ℤ] Grid d)
    (hu : ∀ i, q i^m = a^(s i)*mono g (E (unit i))) (b : Grid d) :
    ∃ t : ℤ,(mono q b)^m = a^t*mono g (E b) := by
  have hE : E b = ∑ i, b i • E (unit i) := by
    simpa only [map_sum,map_smul] using (congrArg E (expand b)).symm
  have hh (U : Finset (Fin d)) : (∏ i∈U,(a^(s i))^(b i)) = a^(∑ i∈U,s i*b i) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih => rw [prod_insert hi,sum_insert hi,zpow_add₀ ha,ih,zpow_mul]
  refine ⟨∑ i,s i*b i,?_⟩
  rw [hE,Toric.Basis.mono_sum hi,mono,←prod_pow,←hh,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mono_zsmul,←mul_zpow,←hu,←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]

end SplitAxis

end Mixed

end ComplexGap

end Directions.Critical
