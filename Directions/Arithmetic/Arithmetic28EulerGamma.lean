module

public import Directions.Arithmetic.Arithmetic28Mellin
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Identification of the constant

The probability densities (s − 1)t⁻ˢ escape to infinity as s decreases to
one. On every fixed bounded interval they are bounded by a vanishing
multiple of the density at s = 2. This permits an integrable singularity
of log log t at the lower endpoint.
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory
open ArithmeticFunction hiding log id
open scoped Topology Classical

namespace Directions.Arithmetic.Mertens

private lemma density_compact {s t R : ℝ} (hs : 1 < s) (ht : 1 < t) (hr : t ≤ R) :
    density s t ≤ (s - 1) * R^2 * density 2 t := by
  have ht' : 0 < t := by linarith
  calc
    density s t ≤ (s - 1) * 1 :=
      mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_of_nonpos ht.le (by linarith))
        (by linarith)
    _ = (s - 1) * t^2 * density 2 t := by
      rw [density, rpow_neg ht'.le, rpow_two]
      field_simp
      ring
    _ ≤ (s - 1) * R^2 * density 2 t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht'.le hr 2) (by linarith)) (density_nonneg one_lt_two ht)

private lemma density_bound {s t R b ε : ℝ} (hs : 1 < s) (ht : 1 < t)
    (he : 0 < ε) (hb : R ≤ t → |b| < ε) :
    ‖b * density s t‖ ≤ ε * density s t + (s-1) * R^2 * ‖b * density 2 t‖ := by
  rw [norm_mul, Real.norm_eq_abs, norm_of_nonneg (density_nonneg hs ht),
    norm_mul, Real.norm_eq_abs, norm_of_nonneg (density_nonneg one_lt_two ht)]
  rcases le_total R t with h|h
  · refine le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (hb h).le (density_nonneg hs ht)) ?_
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (density_nonneg one_lt_two ht))
  · refine le_add_of_nonneg_of_le (mul_nonneg he.le (density_nonneg hs ht)) ?_
    rw [mul_left_comm ((s-1) * R^2)]
    exact mul_le_mul_of_nonneg_left (density_compact hs ht h) (abs_nonneg _)

/-- Abelian limit for Mellin averages on the half-line. -/
theorem average_zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hi : ∀ s : ℝ, 1 < s → IntegrableOn (fun t => f t * density s t) (Set.Ioi 1)) :
    Tendsto (fun s => ∫ t in Set.Ioi 1, f t * density s t) (𝓝[>] 1) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hε := half_pos he
  obtain ⟨R,hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hf (ε/2) hε)
  let B := ∫ t in Set.Ioi 1, ‖f t * density 2 t‖
  have ht : Tendsto (fun s : ℝ => (s - 1) * R^2 * B) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h.sub_const 1).mul_const (R^2)).mul_const B
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hε] with s hs hs'
  change 1 < s at hs
  have h₁ := (density_integrable hs).const_mul (ε/2)
  have h₂ := (hi 2 one_lt_two).norm.const_mul ((s-1)*R^2)
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hi s hs).norm (h₁.add h₂) ?_)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact density_bound hs ht' hε fun h => by simpa [Real.dist_eq] using hR t h
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, density_one hs, mul_one]
    change ε / 2 + (s - 1) * R^2 * B < ε
    linarith

private def centered (t : ℝ) : ℝ := total t - log (log t) - offset

private lemma comparison_integral {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t => centered t * density s t) (Set.Ioi 1) ∧
      (∫ t in Set.Ioi 1, centered t * density s t) =
        log (riemannZeta s).re + log (s - 1) + eulerMascheroniConstant - offset := by
  obtain ⟨hζ, hi⟩ := total_mellin hs
  have hg := (Real.integrableOn_log_log_mul_rpow hs).const_mul (s-1)
  have hc := (density_integrable hs).const_mul offset
  have he : (fun t => centered t * density s t) =
      (fun t => total t * density s t - (s-1) * (log (log t) * t ^ (-s)) -
        offset * density s t) := by
    ext t
    unfold centered density
    ring
  rw [he]
  refine ⟨(hi.sub hg).sub hc, ?_⟩
  have hd : IntegrableOn (fun t => total t * density s t - (s-1) *
      (log (log t) * t ^ (-s))) (Set.Ioi 1) := hi.sub hg
  rw [integral_sub hd hc, integral_sub hi hg, hζ,
    integral_const_mul, integral_const_mul, density_one hs, mul_one,
    Real.eulerMascheroniConstant_eq_neg_integral_log_log hs]
  ring

/-- The constant in the Mangoldt form of the second theorem is γ. -/
theorem offset_eq_gamma : offset = eulerMascheroniConstant := by
  have hz := (Asymptotics.isLittleO_one_iff ℝ).mp
    log_riemannZeta_add_log_sub_isLittleO_ofReal
  have h₁ := average_zero (f := centered) (by unfold centered; simpa using total_limit.sub_const offset)
    (fun _ hs => (comparison_integral hs).1)
  have h₂ := (hz.add_const eulerMascheroniConstant).sub_const offset
  have he := tendsto_nhds_unique h₁ (h₂.congr' (eventually_nhdsWithin_of_forall
    fun s hs => (comparison_integral hs).2.symm))
  linarith

theorem total_mertens :
    Tendsto (fun x => total x - log (log x)) atTop (𝓝 eulerMascheroniConstant) :=
  offset_eq_gamma ▸ total_limit

end Directions.Arithmetic.Mertens
