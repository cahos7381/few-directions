module

public import Directions.Rigidity.BandGapSlopesRectangle

/-!
# Equality of finite slope measures from countably many half-line tests
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


theorem right_iic_measure {η : Measure ℝ} (x : ℝ)
    (hf : ∃ r > x, η (Set.Iic r) ≠ ⊤) :
    Tendsto (fun r => η (Set.Iic r)) (𝓝[>] x) (𝓝 (η (Set.Iic x))) := by
  have he : (⋂ r > x, Set.Iic r) = Set.Iic x := by
    ext z
    simp only [Set.mem_iInter,Set.mem_Iic]
    constructor
    · intro h
      by_contra! hz
      obtain ⟨t,ht,ht'⟩ := exists_between hz
      exact ht'.not_ge (h t ht)
    exact fun h _ hr => h.trans hr.le
  rw [← he]
  exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ h => Set.Iic_subset_Iic.mpr h) hf

theorem iic_le_of_rational {η : Measure ℝ} (x : ℝ)
    (hf : ∃ r > x, ν (Set.Iic r) ≠ ⊤)
    (h : ∀ r : ℚ, η (Set.Iic (r:ℝ)) ≤ ν (Set.Iic (r:ℝ))) :
    η (Set.Iic x) ≤ ν (Set.Iic x) := by
  by_contra! hlt
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((right_iic_measure x hf).eventually_lt_const hlt)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < δ from hδ)
  exact (hu (show (q:ℝ) ∈ Set.Ioo x δ from ⟨hq,hq'⟩)).not_ge
    ((measure_mono (Set.Iic_subset_Iic.mpr hq.le)).trans (h q))

theorem ext_rational_iic {η : Measure ℝ} [IsFiniteMeasure η]
    (h : ∀ r : ℚ, η (Set.Iic (r:ℝ)) = ν (Set.Iic (r:ℝ))) : η = ν := by
  apply Measure.ext_of_Iic
  intro x
  obtain ⟨q,hq,_⟩ := exists_rat_btwn (show x < x+1 by linarith)
  exact le_antisymm
    (iic_le_of_rational x ⟨q,hq,by rw [← h q]; exact measure_ne_top _ _⟩ (fun r => (h r).le))
    (iic_le_of_rational x ⟨q,hq,measure_ne_top _ _⟩ (fun r => (h r).ge))

end BandGap

end Directions
