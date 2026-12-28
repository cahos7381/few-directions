module

public import Directions.Reduction.BandGapAtomMass

/-!
# A finite noncollinear set of limiting sites carrying more than nine tenths of the mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem noncollinear_atoms (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (ha : ∀ᵐ z ∂μ, z ∈ atoms μ) :
    ∃ V : Finset ℂ, (↑V : Set ℂ) ⊆ atoms μ ∧ ¬ Collinear ℝ (↑V : Set ℂ) := by
  have hx (p d : ℂ) : ∃ z ∈ atoms μ, z ∉ rayLine p d := by
    by_contra! h
    exact positive_complement hl hp hn p d (mem_ae_iff.mp (ha.mono h))
  obtain ⟨x,hx'⟩ := ha.exists
  obtain ⟨y,hy,hxy⟩ := hx x 0
  obtain ⟨z,hz,hz'⟩ := hx x (code (y-x))
  have hn₁ : x ≠ y := by
    intro h
    apply hxy
    simp [rayLine,h]
  have hn₂ : x ≠ z := by
    intro h
    apply hz'
    simp [rayLine,h]
  refine ⟨{x,y,z},?_,?_⟩
  · intro p h
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl <;> assumption
  simp only [coe_insert, coe_singleton]
  exact fun h => hz' ((rayLine_code hn₂.symm).mpr ((collinear_iff_code hn₁ hn₂).mp h).symm)

theorem many_atoms (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (ha : ∀ᵐ z ∂μ, z ∈ atoms μ) :
    ∃ V : Finset ℂ, (∀ z ∈ V, z ∈ live μ) ∧
      ¬ Collinear ℝ (↑V : Set ℂ) ∧ 9/10 < μ.real V := by
  obtain ⟨W,hW,hnW⟩ := noncollinear_atoms hl hp hn ha
  obtain ⟨Z,hZ,hM⟩ := finite_atom_mass ha (show (9:ℝ)/10 < 1 by norm_num)
  refine ⟨W ∪ Z, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with h|h
    · exact atom_live (hW h)
    exact atom_live (hZ h)
  · exact fun h => hnW (h.subset (show (↑W : Set ℂ) ⊆ ↑(W ∪ Z) from subset_union_left))
  · exact hM.trans_le (measureReal_mono (show (↑Z : Set ℂ) ⊆ ↑(W ∪ Z) from subset_union_right))

end BandGap

end Directions
