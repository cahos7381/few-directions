module

public import Directions.Reduction.BandGapTangentCarrier

/-!
# The centered complex second moment rules out a constant observation direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

variable [NullSingletonClass μ]

theorem norm_square_positive (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B) :
    (∫ z, ‖z‖ ^ 2 ∂μ) ≠ 0 := by
  intro h
  have hn : 0 ≤ᵐ[μ] (fun z => ‖z‖^2) := Eventually.of_forall fun z => sq_nonneg _
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn (square_integrable hb)).mp h
  obtain ⟨z,hz,hz'⟩ := (hzero.and (μ.ae_ne 0)).exists
  exact hz' (by simpa using hz)

omit [NullSingletonClass μ] in
theorem conj_shift {p : ℂ} (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B) (hz : (∫ z, z ∂μ) = 0) :
    (∫ z, conj (z-p) ∂μ) = -conj p := by
  rw [integral_conj, integral_sub (bounded_integrable hb) (integrable_const _), hz]
  simp

theorem no_single_view (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B)
    (hz : (∫ z, z ∂μ) = 0) (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (p d : ℂ) (hs : ∀ᵐ q ∂μ, code (q-p) = d) : False := by
  have hline : ∀ᵐ q ∂μ, q-p = d * conj (q-p) := by
    filter_upwards [hs] with q hq
    rw [← hq, code_cancel]
  have hcenter : p = d * conj p := by
    have he := integral_congr_ae hline
    rw [integral_sub (bounded_integrable hb) (integrable_const _), hz,
      integral_const_mul, conj_shift hb hz] at he
    simpa using he
  have hsq : ∀ᵐ q ∂μ, q^2 = d * (↑(‖q‖^2) : ℂ) := by
    filter_upwards [hline] with q hq
    rw [map_sub, mul_sub, ← hcenter] at hq
    have hq' : q = d * conj q := sub_left_inj.mp hq
    rw [Complex.sq_norm, ← mul_conj, mul_left_comm, ← hq', pow_two]
  have he := integral_congr_ae hsq
  have hr : (∫ z, (↑(‖z‖^2) : ℂ) ∂μ) = ((∫ z, ‖z‖^2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun z => ‖z‖^2)
  rw [hi, integral_const_mul, hr] at he
  obtain ⟨q,hq,hne⟩ := (hs.and (μ.ae_ne p)).exists
  have hd : d ≠ 0 := by
    rw [← hq]
    exact norm_ne_zero_iff.mp (by rw [code_norm (sub_ne_zero.mpr hne)]; norm_num)
  exact (mul_ne_zero hd (Complex.ofReal_ne_zero.mpr (norm_square_positive hb))) he.symm

end BandGap

end Directions
