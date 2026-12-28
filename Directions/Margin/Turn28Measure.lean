module

public import Directions.Margin.Turn28Finite

/-!
# Covariance of line-nullity and the non-reconstruction condition
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.Turn28

open BandGap BandGap.Sift Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {P : Finset ℂ} {p u : ℂ} {C α : ℝ} {φ : ℕ → ℕ}


def spin (u : ℂ) (μ : Measure ℂ) := μ.map (fun x => u*x)

theorem measurable (u : ℂ) : Measurable (fun x : ℂ => u*x) := by fun_prop

theorem probability (u : ℂ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (spin u μ) := by
  constructor
  rw [spin,Measure.map_apply (measurable u) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem diffuse (hu : ‖u‖ = 1) [NullSingletonClass μ] : NullSingletonClass (spin u μ) := by
  constructor
  intro x
  obtain ⟨p,rfl⟩ := (multiplyBy u (ne_zero hu)).surjective x
  rw [spin,Measure.map_apply (measurable u) (measurableSet_singleton _)]
  exact measure_mono_null (fun _ h => injective hu h) (measure_singleton p)

theorem line (hu : ‖u‖ = 1) (hl : ∀ p d, μ (rayLine p d) = 0) :
    ∀ p d, spin u μ (rayLine p d) = 0 := by
  intro p d
  obtain ⟨a,rfl⟩ := (multiplyBy u (ne_zero hu)).surjective p
  rw [spin,Measure.map_apply (measurable u) (rayLine_closed _ _).measurableSet]
  apply measure_mono_null _ (hl a (d * conj u / u))
  intro z hz
  change u*z-u*a = d * conj (u*z-u*a) at hz
  rw [← mul_sub,map_mul] at hz
  change z-a = d * conj u / u * conj (z-a)
  apply mul_left_cancel₀ (ne_zero hu)
  rw [hz,← mul_assoc u,mul_div_cancel₀ _ (ne_zero hu),mul_assoc]

theorem graph (hu : ‖u‖ = 1) [IsFiniteMeasure μ] (hg : NoReconstruction μ) :
    NoReconstruction (spin u μ) := by
  intro K hk ho
  rw [spin,Measure.map_prod_map μ μ (measurable u) (measurable u),
    Measure.map_apply (by fun_prop) hk.measurableSet]
  let e := Homeomorph.mulLeft₀ u (ne_zero hu)
  apply hg _ ((e.prodCongr e).isCompact_preimage.mpr hk)
  constructor
  · intro a ha he
    exact ho.1 _ ha (congrArg (fun z => u*z) he)
  intro a ha b hb he hd
  apply injective hu
  apply ho.2 _ ha _ hb (congrArg (fun z => u*z) he)
  change code (u*a.2-u*a.1) = code (u*b.2-u*b.1)
  rw [← mul_sub,← mul_sub,code_mul,code_mul,hd]

end Directions.Turn28
