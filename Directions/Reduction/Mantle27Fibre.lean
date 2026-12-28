module

public import Directions.Reduction.Mantle27Projection

/-!
# Measurable transfers on fibres of a projected cap
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {π : Ω → Y} {z w : Ω → ℝ} {f g a b : Y → ℝ}

/-- `f` is the density of the projected submeasure with source density `z`. -/
def Projects (μ : Measure Ω) (π : Ω → Y) (z : Ω → ℝ) (f : Y → ℝ) : Prop :=
  ∀ u : Y → ℝ, Measurable u → Integrable u (μ.map π) →
    (∫ x, u (π x) * z x ∂μ) = ∫ y, u y * f y ∂μ.map π

theorem Projects.congr (h : Projects μ π z f) (hz : z =ᵐ[μ] w)
    (hf : f =ᵐ[μ.map π] g) : Projects μ π w g := by
  intro u hu hi
  have e₁ : (fun x => u (π x) * z x) =ᵐ[μ] fun x => u (π x) * w x := by
    filter_upwards [hz] with x hx
    rw [hx]
  have e₂ : (fun y => u y * f y) =ᵐ[μ.map π] fun y => u y * g y := by
    filter_upwards [hf] with y hy
    rw [hy]
  rw [← integral_congr_ae e₁,← integral_congr_ae e₂]
  exact h u hu hi

theorem Projects.mass [IsFiniteMeasure μ] (h : Projects μ π z f) :
    (∫ x, z x ∂μ) = ∫ y, f y ∂μ.map π := by
  simpa only [one_mul] using h (fun _ => 1) measurable_const (integrable_const _)

theorem Fraction.pull (hf : Fraction (μ.map π) f) (hπ : Measurable π) :
    Fraction μ (fun x => f (π x)) :=
  ⟨hf.measurable.comp hπ,(hπ.quasiMeasurePreserving μ).ae hf.valid⟩

theorem projects_pull (hf : Fraction (μ.map π) f) (hπ : Measurable π) :
    Projects μ π (fun x => f (π x)) f := by
  intro u hu _
  exact (integral_map hπ.aemeasurable (hu.mul hf.measurable).aestronglyMeasurable).symm

theorem Projects.complement (h : Projects μ π z f) (hπ : Measurable π)
    (hz : Fraction μ z) (hf : Fraction (μ.map π) f) :
    Projects μ π (fun x => 1-z x) (fun y => 1-f y) := by
  intro u hu hi
  have ih : Integrable (fun x => u (π x)) μ :=
    (integrable_map_measure hu.aestronglyMeasurable hπ.aemeasurable).mp hi
  have ih₁ := ih.mul_bdd hz.measurable.aestronglyMeasurable hz.box.bound
  have ih₂ := hi.mul_bdd hf.measurable.aestronglyMeasurable hf.box.bound
  simp only [mul_sub,mul_one]
  rw [integral_sub ih ih₁,integral_sub hi ih₂,h u hu hi,
    integral_map hπ.aemeasurable hu.aestronglyMeasurable]

theorem Projects.scale (h : Projects μ π z f) (ha : Fraction (μ.map π) a) :
    Projects μ π (fun x => a (π x) * z x) (fun y => a y * f y) := by
  intro u hu hi
  simp only [← mul_assoc]
  exact h _ (hu.mul ha.measurable) (hi.mul_bdd ha.measurable.aestronglyMeasurable ha.box.bound)

theorem Projects.add (h : Projects μ π z f) (h' : Projects μ π w g) (hπ : Measurable π)
    (hz : Fraction μ z) (hw : Fraction μ w)
    (hf : Fraction (μ.map π) f) (hg : Fraction (μ.map π) g) :
    Projects μ π (fun x => z x + w x) (fun y => f y + g y) := by
  intro u hu hi
  have ih : Integrable (fun x => u (π x)) μ :=
    (integrable_map_measure hu.aestronglyMeasurable hπ.aemeasurable).mp hi
  have ih₁ := ih.mul_bdd hz.measurable.aestronglyMeasurable hz.box.bound
  have ih₂ := ih.mul_bdd hw.measurable.aestronglyMeasurable hw.box.bound
  have ih₃ := hi.mul_bdd hf.measurable.aestronglyMeasurable hf.box.bound
  have ih₄ := hi.mul_bdd hg.measurable.aestronglyMeasurable hg.box.bound
  simp only [mul_add]
  rw [integral_add ih₁ ih₂,integral_add ih₃ ih₄,h u hu hi,h' u hu hi]

theorem Fraction.times (hz : Fraction μ z) (hw : Fraction μ w) :
    Fraction μ (fun x => z x * w x) := by
  refine ⟨hz.measurable.mul hw.measurable,?_⟩
  filter_upwards [hz.valid,hw.valid] with x hx hy
  exact ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem Projects.mix (h : Projects μ π z f) (hπ : Measurable π)
    (hz : Fraction μ z) (hf : Fraction (μ.map π) f)
    (ha : Fraction (μ.map π) a) (hb : Fraction (μ.map π) b) :
    Projects μ π (fun x => a (π x) * z x + b (π x) * (1-z x))
      (fun y => a y * f y + b y * (1-f y)) :=
  (h.scale ha).add ((h.complement hπ hz hf).scale hb) hπ
    ((ha.pull hπ).times hz) ((hb.pull hπ).times hz.complement)
    (ha.times hf) (hb.times hf.complement)

end Directions.Mantle
