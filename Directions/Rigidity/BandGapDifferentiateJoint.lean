module

public import Directions.Rigidity.BandGapDifferentiateTest

/-!
# Joint measurability of the observer and angular windows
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


theorem half_interval_joint {α : Type} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (i : Bool) (r : ℝ) :
    MeasurableSet {a | g a ∈ halfInterval (f a) i r} := by
  cases i <;> simp only [halfInterval,Bool.false_eq_true,ite_true,ite_false,Set.mem_Icc,
    Set.ofPred_and]
  · exact (measurableSet_le (hf.sub measurable_const) hg).inter (measurableSet_le hg hf)
  exact (measurableSet_le hf hg).inter (measurableSet_le hg (hf.add measurable_const))

theorem side_measurable (γ : Measure ℝ) [IsFiniteMeasure γ] (i : Bool) (r : ℝ) :
    Measurable (fun v => side γ v i r) := by
  have h : MeasurableSet {u : ℝ × ℝ | u.2 ∈ halfInterval u.1 i r} :=
    half_interval_joint measurable_fst measurable_snd i r
  simp_rw [side_eq]
  exact (measurable_measure_prodMk_left (ν:=γ) h).ennreal_toReal

theorem window_measurable (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ]
    (r : ℝ) : Measurable (fun v => window γ v r) := by
  simp_rw [window_split]
  exact (side_measurable γ true r).add (side_measurable γ false r)

theorem observer_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (I : XInterval) (i : Bool) (r : ℝ) :
    Measurable (fun u : ℂ × ℝ => observerWindow μ u.1 I u.2 i r) := by
  have h : MeasurableSet {w : (ℂ × ℝ) × ℂ |
      w.2 ∈ xTube I ∧ slope w.1.1 w.2 ∈ halfInterval w.1.2 i r} := by
    rw [Set.ofPred_and]
    exact (measurable_snd (x_tube_measurable I)).inter
      (half_interval_joint (measurable_snd.comp measurable_fst)
        (slope_joint_measurable.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) i r)
  exact (measurable_measure_prodMk_left (ν:=μ) h).ennreal_toReal

end BandGap

end Directions
