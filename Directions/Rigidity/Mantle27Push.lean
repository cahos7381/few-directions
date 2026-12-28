module

public import Directions.Rigidity.Mantle27HankelCharge
public import Directions.Rigidity.Mantle27Mask
public import Directions.Reduction.Mantle27Adjust

/-!
# Recovering the projected density of a feasible submeasure
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ] {f g : X → ℝ} {A D : Set X}
  {π : X → Y} {u : Y → ℝ} {b : ℝ}

omit [IsFiniteMeasure μ] in
theorem Fraction.restrict (hf : Fraction μ f) (A : Set X) : Fraction (μ.restrict A) f :=
  ⟨hf.measurable,ae_restrict_of_ae hf.valid⟩

omit [IsFiniteMeasure μ] in
theorem Fraction.part_map (hf : Fraction μ f) (hu : Fraction (μ.map π) u)
    (hπ : Measurable π) (he : (partMeasure μ f).map π = partMeasure (μ.map π) u) :
    Projects μ π f u := by
  intro w hw _
  rw [← hf.part_integral,← hu.part_integral,← he,
    integral_map hπ.aemeasurable hw.aestronglyMeasurable]

theorem Fraction.projects (hf : Fraction μ f) (hπ : Measurable π) :
    ∃ u, Fraction (μ.map π) u ∧ Projects μ π f u := by
  let ρ := (partMeasure μ f).map π
  have hh : ρ ≤ μ.map π := Measure.map_mono hf.part_le hπ
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hh
  have hu := fraction_of_le hh
  refine ⟨_,hu,hf.part_map hu hπ ?_⟩
  apply (ρ.withDensity_rnDeriv_eq _ (Measure.absolutelyContinuous_of_le hh)).symm.trans
  apply withDensity_congr_ae
  filter_upwards [ρ.rnDeriv_lt_top (μ.map π)] with y hy
  exact (ENNReal.ofReal_toReal hy.ne).symm

omit [IsFiniteMeasure μ] in
theorem Fraction.extend (hf : Fraction (μ.restrict A) f) (hA : MeasurableSet A) :
    Fraction μ (A.indicator f) := by
  refine ⟨hf.measurable.indicator hA,?_⟩
  filter_upwards [(ae_restrict_iff' hA).mp hf.valid] with x hx
  by_cases ha : x ∈ A
  · rw [indicator_of_mem ha]
    exact hx ha
  simp [ha]

omit [IsFiniteMeasure μ] in
theorem Fraction.extend_le (hf : Fraction (μ.restrict A) f) (hA : MeasurableSet A) :
    A.indicator f ≤ᵐ[μ] mark A := by
  filter_upwards [(ae_restrict_iff' hA).mp hf.valid] with x hx
  by_cases ha : x ∈ A
  · simp only [mark,indicator_of_mem ha]
    exact (hx ha).2
  simp [mark,ha]

omit [IsFiniteMeasure μ] in
theorem Capped.supported (hf : Capped μ (mark A) b f) :
    f =ᵐ[μ] A.indicator f := by
  filter_upwards [hf.fraction.nonneg,hf.cap] with x hx h
  by_cases ha : x ∈ A
  · exact (indicator_of_mem ha f).symm
  rw [indicator_of_notMem ha]
  exact le_antisymm (by simpa [mark,ha] using h) hx

omit [IsFiniteMeasure μ] in
theorem Capped.restrict_mass (hf : Capped μ (mark A) b f) (hA : MeasurableSet A) :
    (∫ x in A, f x ∂μ) = b := by
  rw [← integral_indicator hA,← integral_congr_ae hf.supported,hf.mass]

omit [IsFiniteMeasure μ] in
theorem Projects.extend (hu : Projects (μ.restrict A) π f u)
    (hA : MeasurableSet A) :
    Projects (μ.restrict A) π (A.indicator f) u :=
  hu.congr ((ae_restrict_mem hA).mono fun _ hx => (indicator_of_mem hx f).symm) EventuallyEq.rfl

theorem Projects.capped (hu : Projects (μ.restrict A) π f u)
    (hA : MeasurableSet A) (hf : Fraction (μ.restrict A) f) :
    Capped μ (mark A) (∫ y, u y ∂(μ.restrict A).map π) (A.indicator f) :=
  ⟨hf.extend hA,hf.extend_le hA,by rw [integral_indicator hA,hu.mass]⟩

end Directions.Mantle
