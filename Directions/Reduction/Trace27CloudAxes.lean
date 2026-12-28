module

public import Directions.Reduction.Trace27CloudCount

/-!
# No-line properties of an arbitrary centered affine cloud
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap
open scoped Topology Classical ComplexConjugate

variable {μ : Measure ℂ} {o : ℂ} {ρ : Measure (ℝ × ℝ)}

def centered (μ : Measure ℂ) (o : ℂ) := μ.map (axis o)

instance probability_centered [IsProbabilityMeasure μ] (o : ℂ) :
    IsProbabilityMeasure (centered μ o) := by
  constructor
  rw [centered,Measure.map_apply (axis_continuous o).measurable MeasurableSet.univ,
    preimage_univ,measure_univ]

structure NoLines (ρ : Measure (ℝ × ℝ)) : Prop where
  vertical : ∀ a : ℝ, ρ (Prod.fst ⁻¹' {a}) = 0
  oblique : ∀ s b : ℝ, ρ (intercept s ⁻¹' {b}) = 0

theorem axis_noLines (h : ∀ p d, μ (rayLine p d) = 0) (o : ℂ) :
    NoLines (centered μ o) := by
  constructor
  · intro a
    rw [centered,Measure.map_apply (axis_continuous o).measurable
      (measurable_fst (measurableSet_singleton a))]
    apply measure_mono_null _ (h (o+a) (-1))
    intro p hp
    change p.re - o.re = a at hp
    change p - (o+a) = (-1:ℂ) * conj (p - (o+a))
    apply Complex.ext <;> simp <;> linarith
  · intro s b
    rw [centered,Measure.map_apply (axis_continuous o).measurable
      (intercept_measurable _ (measurableSet_singleton b))]
    let d : ℂ := ⟨1,s⟩
    have hd : conj d ≠ 0 := by
      intro he
      have h' := congrArg Complex.re he
      simp [d] at h'
    apply measure_mono_null _ (h (o+Complex.I*b) (d / conj d))
    intro p hp
    change p.im - o.im - s*(p.re-o.re) = b at hp
    let w := p-(o+Complex.I*b)
    change w = (d / conj d) * conj w
    rw [div_mul_eq_mul_div,eq_div_iff hd]
    apply Complex.ext <;> simp [w,d] <;> linarith only [hp]

theorem NoLines.center (h : NoLines ρ) : NoCenterLines ρ := by
  constructor
  · exact measure_eq_zero_iff_ae_notMem.mp (h.vertical 0)
  · intro u
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h.vertical 0),
      measure_eq_zero_iff_ae_notMem.mp (h.oblique u 0)] with p hp hq
    intro he
    have hn : p.1 ≠ 0 := hp
    change p.2 / p.1 = u at he
    exact hq (sub_eq_zero.mpr ((div_eq_iff hn).mp he))

end SampleScreen

end Trace
end Directions
