module

public import Directions.Rigidity.Mantle27RealCut

/-!
# Symmetric positive kernels with bounded row sums
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ} {C : ℝ}
  {K : X → X → ℝ} {Q : ℕ → X → X → ℝ}

def mark (S : Set X) := S.indicator (fun _ => (1 : ℝ))

omit [IsFiniteMeasure μ] in
theorem fraction_mark (hS : MeasurableSet S) : Fraction μ (mark S) := by
  refine ⟨measurable_const.indicator hS,ae_of_all _ fun x => ?_⟩
  by_cases hx : x ∈ S <;> simp [mark,hx]

omit [IsFiniteMeasure μ] in
theorem integral_mark (hS : MeasurableSet S) (f : X → ℝ) :
    (∫ x, mark S x * f x ∂μ) = ∫ x in S, f x ∂μ := by
  rw [← integral_indicator hS]
  exact integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ S <;> simp [mark,hx])

structure RowBound (μ : Measure X) (K : X → X → ℝ) (C : ℝ) : Prop where
  positive : 0 < C
  measurable : Measurable (Function.uncurry K)
  nonneg : ∀ x y, 0 ≤ K x y
  symmetric : ∀ x y, K x y = K y x
  rows : ∀ᵐ x ∂μ, Integrable (K x) μ ∧ (∫ y, K x y ∂μ) ≤ C

theorem RowBound.integrable (h : RowBound μ K C) :
    Integrable (Function.uncurry K) (μ.prod μ) := by
  rw [integrable_prod_iff h.measurable.aestronglyMeasurable]
  refine ⟨h.rows.mono fun _ hx => hx.1,?_⟩
  apply Integrable.of_bound (h.measurable.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable C
  filter_upwards [h.rows] with x hx
  simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (h.nonneg _ _)]
  rw [abs_of_nonneg (integral_nonneg (h.nonneg x))]
  exact hx.2

def scaledPotential (μ : Measure X) (K : X → X → ℝ) (C : ℝ) (f : X → ℝ) (x : X) :=
  potential μ K f x / C

theorem RowBound.measurable_potential (h : RowBound μ K C) (hf : Fraction μ f) :
    Measurable (potential μ K f) :=
  (h.measurable.mul (hf.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

omit [IsFiniteMeasure μ] in
theorem RowBound.potential_bound (h : RowBound μ K C) (hf : Fraction μ f) :
    ∀ᵐ x ∂μ, potential μ K f x ∈ Icc (0:ℝ) C := by
  filter_upwards [h.rows] with x hx
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hf.nonneg] with y hy
    exact mul_nonneg (h.nonneg x y) hy
  refine (integral_mono_ae (hf.box.integrable_prod hx.1) hx.1 ?_).trans hx.2
  filter_upwards [hf.valid] with y hy
  exact mul_le_of_le_one_right (h.nonneg x y) hy.2

theorem RowBound.fraction (h : RowBound μ K C) (hf : Fraction μ f) :
    Fraction μ (scaledPotential μ K C f) := by
  refine ⟨(h.measurable_potential hf).div_const _,?_⟩
  filter_upwards [h.potential_bound hf] with x hx
  exact ⟨div_nonneg hx.1 h.positive.le,(div_le_one h.positive).mpr hx.2⟩

theorem RowBound.scaled_pairing (h : RowBound μ K C) (hf : Fraction μ f) (hg : Fraction μ g) :
    (∫ x, g x * scaledPotential μ K C f x ∂μ) = interact μ K f g / C := by
  rw [interact_comm h.symmetric,interact_eq_potential h.integrable hg.box hf.box,
    ← integral_div]
  simp only [scaledPotential,← mul_div_assoc,mul_comm _ (potential μ K f _)]

end Directions.Mantle
