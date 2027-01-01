/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.TBLattice
public import Toric31.Coordinates.TBIndependent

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

theorem expand (b : Grid d) : ∑ i,b i • unit i = b := by
  have hs (i : Fin d) : b i • unit i = Pi.single i (b i) := by
    funext j
    by_cases he : j=i
    · subst j; simp [unit]
    simp [unit,he]
  simp_rw [hs]
  exact univ_sum_single b

theorem change (hi : AlgebraicIndependent ℚ g) (E : Grid d →ₗ[ℤ] Grid d)
    (hu : ∀ i, q i^m = mono g (E (unit i))) (b : Grid d) :
    (mono q b)^m = mono g (E b) := by
  have hE : E b = ∑ i, b i • E (unit i) := by
    simpa only [map_sum,map_smul] using (congrArg E (expand b)).symm
  rw [hE,mono_sum hi,mono,←prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [mono_zsmul,←hu,←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]

/-- Lift a lattice basis in the original multiplier group. -/
theorem basis (hi : AlgebraicIndependent ℚ g) (hg : ∀ i, g i ∈ L) (hm : 0<m) :
    ∃ q : Fin d → ℂ, AlgebraicIndependent ℚ q ∧ (∀ i, q i ∈ generated L) ∧
      (∀ a ∈ lattice L hi m, ∃ b : Grid d, (mono q b)^m = mono g a) := by
  obtain ⟨F⟩ := equiv hi hg hm
  let E := (lattice L hi m).subtype.comp F.toLinearMap
  have hl (i : Fin d) : ∃ x ∈ generated L, x^m = mono g (E (unit i)) :=
    (F (unit i)).property
  choose q hq hu using hl
  have hex (a : Grid d) (ha : a ∈ lattice L hi m) :
      ∃ b : Grid d, (mono q b)^m = mono g a := by
    obtain ⟨b,hb⟩ := F.surjective ⟨a,ha⟩
    have he : E b = a := congrArg Subtype.val hb
    exact ⟨b,by rw [change hi E hu,he]⟩
  refine ⟨q,independent hi hm ?_,hq,hex⟩
  intro i
  obtain ⟨b,hb⟩ := hex _ (scale_mem hi hg (unit i))
  rw [mono_nsmul,mono_unit hi] at hb
  exact ⟨m • b,by rw [mono_nsmul,hb]⟩

end Toric.Basis

end ComplexGap


end Directions.Critical
