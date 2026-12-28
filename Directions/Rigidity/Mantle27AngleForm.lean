module

public import Directions.Rigidity.Mantle27Clamp

/-!
# Elementary stability of an angular pairing
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {P : (X → ℝ) → (X → ℝ) → ℝ} {L C e : ℝ} {f g w v : X → ℝ} {A D S T : Set X}

structure AngularForm (μ : Measure X) (P : (X → ℝ) → (X → ℝ) → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  positive : ∀ f, Fraction μ f → ∃ r : X → ℝ, Integrable r μ ∧ 0 ≤ᵐ[μ] r ∧
    ∀ g, P f g = ∫ x, r x*g x ∂μ
  symmetric : ∀ f g, Fraction μ f → Fraction μ g → P f g = P g f
  bound : ∀ f g, Fraction μ f → Fraction μ g → P f g ≤ L * ∫ x, f x ∂μ

theorem AngularData.form {μ : Measure ℂ} [IsFiniteMeasure μ]
    {σ : Measure ℝ} [IsFiniteMeasure σ] {s : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ}
    (h : AngularData μ s C 𝒜 R) (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) :
    AngularForm μ (rowPair μ C R) L := by
  refine ⟨?_,?_,fun _ _ hf hg => h.symmetric hf hg,fun _ _ hf hg => h.bound hv hs hf hg⟩
  · exact ge_of_tendsto hs.limit (eventually_mem_nhdsWithin.mono fun _ ha =>
      boxMean_nonneg σ s ha)
  intro f hf
  have hp := (h.view.bounded 1 zero_lt_one).1.positive
  have hr := (h.means f hf).fraction
  exact ⟨response C R f,hr.integrable.const_mul C,
    hr.nonneg.mono (fun _ hx => mul_nonneg hp.le hx),fun _ => rfl⟩

omit [IsFiniteMeasure μ] in
theorem Fraction.absDiff (hf : Fraction μ f) (hg : Fraction μ g) :
    Fraction μ (fun x => |f x-g x|) := by
  refine ⟨continuous_abs.measurable.comp (hf.measurable.sub hg.measurable),?_⟩
  filter_upwards [(hg.diff hf).bound] with x hx
  exact ⟨abs_nonneg _,by simpa only [Real.norm_eq_abs] using hx⟩

omit [IsFiniteMeasure μ] in
theorem AngularForm.mono (h : AngularForm μ P L) (hf : Fraction μ f) (hg : Fraction μ g)
    (hw : Fraction μ w) (he : g ≤ᵐ[μ] w) : P f g ≤ P f w := by
  obtain ⟨r,hr,hp,hv⟩ := h.positive f hf
  rw [hv,hv]
  apply integral_mono_ae (hg.box.integrable_prod hr) (hw.box.integrable_prod hr)
  filter_upwards [he,hp] with x hx hy
  exact mul_le_mul_of_nonneg_left hx hy

omit [IsFiniteMeasure μ] in
theorem AngularForm.gap (h : AngularForm μ P L) (hf : Fraction μ f)
    (hg : Fraction μ g) (hw : Fraction μ w) :
    |P f g-P f w| ≤ P f (fun x => |g x-w x|) := by
  obtain ⟨r,hr,hp,hv⟩ := h.positive f hf
  rw [hv,hv,hv,← integral_sub (hg.box.integrable_prod hr) (hw.box.integrable_prod hr),
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hg.absDiff hw).box.integrable_prod hr)
  filter_upwards [hp] with x hx
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx]

omit [IsFiniteMeasure μ] in
theorem AngularForm.lip (h : AngularForm μ P L) (hf : Fraction μ f) (hg : Fraction μ g)
    (hw : Fraction μ w) (he : (∫ x, |g x-w x| ∂μ) ≤ e) :
    |P f g-P f w| ≤ L*e := by
  refine (h.gap hf hg hw).trans ?_
  rw [h.symmetric _ _ hf (hg.absDiff hw)]
  exact (h.bound _ _ (hg.absDiff hw) hf).trans (mul_le_mul_of_nonneg_left he h.nonneg)

end Directions.Mantle
