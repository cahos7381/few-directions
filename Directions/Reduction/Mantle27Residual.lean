module

public import Directions.Reduction.Mantle27Polynomial

/-!
# Error charge from a polynomial approximation to the projected field
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- The positive measure whose log potential is to be reproduced on the target
support. Only its absolutely continuous density and singular part are needed. -/
structure FieldData (R M : ℝ) (H : ℝ → ℝ) (τ : Measure ℝ) (N : Set ℝ) : Prop where
  measurable : Measurable H
  integrable : Integrable H (intervalCap R)
  nullSet : MeasurableSet N
  null : ∀ᵐ y ∂intervalCap R, y ∉ N
  singular : ∀ᵐ y ∂τ, y ∈ N
  bounded : ∀ᵐ y ∂τ, |y| ≤ R
  mass : (∫ y, H y ∂intervalCap R) + τ.real univ = M

/-- The signed error from using a polynomial density. -/
def fieldError (p : Polynomial ℝ) (H : ℝ → ℝ) (N : Set ℝ) (y : ℝ) :=
  if y ∈ N then -1 else p.eval y - H y

variable {R M : ℝ} {H : ℝ → ℝ} {τ : Measure ℝ} {N : Set ℝ}

theorem FieldData.error_measurable (h : FieldData R M H τ N) (p : Polynomial ℝ) :
    Measurable (fieldError p H N) :=
  Measurable.ite h.nullSet measurable_const (p.continuous.measurable.sub h.measurable)

theorem FieldData.error_ac (h : FieldData R M H τ N) (p : Polynomial ℝ) :
    fieldError p H N =ᵐ[intervalCap R] fun y => p.eval y - H y := by
  filter_upwards [h.null] with y hy
  simp [fieldError,hy]

theorem FieldData.error_sing (h : FieldData R M H τ N) (p : Polynomial ℝ) :
    fieldError p H N =ᵐ[τ] fun _ => -1 := by
  filter_upwards [h.singular] with y hy
  simp [fieldError,hy]

variable [IsFiniteMeasure τ]

theorem FieldData.error_integrable (h : FieldData R M H τ N) (p : Polynomial ℝ) :
    Integrable (fieldError p H N) (intervalCap R + τ) :=
  (((intervalPoly_integrable R p).sub' h.integrable).congr (h.error_ac p).symm).add_measure
    ((integrable_const _).congr (h.error_sing p).symm)

theorem FieldData.error_balanced (h : FieldData R M H τ N) {p : Polynomial ℝ}
    (hp : (∫ x, p.eval x ∂intervalCap R) = M) :
    Balanced (intervalCap R + τ) (fieldError p H N) := by
  apply balanced_of_bounded (B := R) (h.error_measurable p) (h.error_integrable p)
  · obtain ⟨h₁,h₂⟩ := integrable_add_measure.mp (h.error_integrable p)
    rw [integral_add_measure h₁ h₂,integral_congr_ae (h.error_ac p),
      integral_congr_ae (h.error_sing p),integral_sub (intervalPoly_integrable R p) h.integrable,
      hp,integral_const,smul_eq_mul]
    linarith only [h.mass]
  refine ae_add_measure_iff.mpr ⟨?_,h.bounded.mono fun _ hy _ => hy⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact fun _ => abs_le.mpr hy

theorem FieldData.error_size (h : FieldData R M H τ N) (p : Polynomial ℝ) :
    (∫ y, |fieldError p H N y| ∂(intervalCap R + τ)) =
      (∫ y, |p.eval y - H y| ∂intervalCap R) + τ.real univ := by
  obtain ⟨h₁,h₂⟩ := integrable_add_measure.mp (h.error_integrable p)
  rw [integral_add_measure h₁.abs h₂.abs]
  congr 1
  · apply integral_congr_ae
    filter_upwards [h.error_ac p] with y hy
    rw [hy]
  have he : (fun y => |fieldError p H N y|) =ᵐ[τ] fun _ => (1:ℝ) := by
    filter_upwards [h.error_sing p] with y hy
    simp only [hy,abs_neg,abs_one]
  rw [integral_congr_ae he,integral_const,smul_eq_mul,mul_one]

def polyField (R : ℝ) (p : Polynomial ℝ) := logPotential (intervalCap R) (fun x => p.eval x)

theorem poly_log_integrable (hR : 0 ≤ R) (p : Polynomial ℝ) (x : ℝ) :
    Integrable (fun y => Real.log (x-y) * p.eval y) (intervalCap R) := by
  have h : IntervalIntegrable Real.log volume (x- -R) (x-R) :=
    intervalIntegral.intervalIntegrable_log'
  have h₀ := h.comp_sub_left x
  rw [sub_sub_cancel,sub_sub_cancel] at h₀
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hR)).mp
    (h₀.mul_continuousOn p.continuous.continuousOn)

omit [IsFiniteMeasure τ] in
theorem FieldData.error_field (h : FieldData R M H τ N) (hR : 0 ≤ R)
    (p : Polynomial ℝ) (x : ℝ)
    (h₁ : Integrable (fun y => Real.log (x-y) * H y) (intervalCap R))
    (h₂ : Integrable (fun y => Real.log (x-y)) τ) :
    logPotential (intervalCap R + τ) (fieldError p H N) x =
      polyField R p x - (logPotential (intervalCap R) H x + logPotential τ 1 x) := by
  let F := fun y => Real.log (x-y) * fieldError p H N y
  have ha : F =ᵐ[intervalCap R] fun y =>
      Real.log (x-y) * p.eval y - Real.log (x-y) * H y := by
    filter_upwards [h.error_ac p] with y hy
    simp only [F,hy,mul_sub]
  have hb : F =ᵐ[τ] fun y => -Real.log (x-y) := by
    filter_upwards [h.error_sing p] with y hy
    simp only [F,hy,mul_neg,mul_one]
  have ia := ((poly_log_integrable hR p x).sub' h₁).congr ha.symm
  have ib := h₂.neg.congr hb.symm
  change (∫ y, F y ∂(intervalCap R + τ)) = _
  rw [integral_add_measure ia ib,integral_congr_ae ha,integral_congr_ae hb,
    integral_sub (poly_log_integrable hR p x) h₁,integral_neg]
  simp only [polyField,logPotential,Pi.one_apply,mul_one]
  ring

theorem countable_field_errors (hR : 0 < R) (M : ℝ) :
    ∃ S : Set (Polynomial ℝ), S.Countable ∧
      ∀ (H : ℝ → ℝ) (τ : Measure ℝ) [IsFiniteMeasure τ] (N : Set ℝ),
        FieldData R M H τ N → ∀ ε : ℝ, 0 < ε →
          ∃ p ∈ S, Balanced (intervalCap R + τ) (fieldError p H N) ∧
            (∫ y, |fieldError p H N y| ∂(intervalCap R + τ)) ≤ 2*ε + 2*τ.real univ := by
  obtain ⟨S,hs,hm,ha⟩ := countable_mass_polynomials hR M
  refine ⟨S,hs,?_⟩
  intro H τ _ N h ε hε
  obtain ⟨p,hp,h₀⟩ := ha H h.integrable ε hε
  refine ⟨p,hp,h.error_balanced (hm p hp),?_⟩
  have h₁ : M - (∫ y, H y ∂intervalCap R) = τ.real univ := by linarith only [h.mass]
  rw [h₁,abs_of_nonneg measureReal_nonneg] at h₀
  rw [h.error_size]
  linarith only [h₀]

end Directions.Mantle
