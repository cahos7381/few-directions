module

public import Directions.Reduction.FrostUniform

/-!
# Uniform convergence to logarithmic potentials for every admissible moving observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {B D : ℝ}
  {ι : Type*} {L : Filter ι} [L.NeBot] {P A : ι → Finset ℂ}

/-- Real logarithms are evaluated at the projected distances. -/
def logValue (μ : Measure ℂ) (d : ℂ → ℝ) := ∫ x, Real.log (d x) ∂μ

def smoothLog (r : ℝ) (d : ℂ → ℝ) (x : ℂ) := Real.log (max r (d x))

theorem smooth_continuous {d : ℂ → ℝ} (hd : Continuous d) (hr : 0<r) :
    Continuous (smoothLog r d) :=
  (continuous_const.max hd).log fun _ => (hr.trans_le (le_max_left ..)).ne'

theorem Cloud.integral_error (h : Cloud L P A μ C α B) {z : ℂ} {d : ℂ → ℝ}
    (hD : 0<D) (hd : ∀ x, ‖x-z‖≤D*d x) (hm : Continuous d) (hr : 0<r) :
    Integrable (fun x => Real.log (d x)) μ ∧
    |(∫ x, smoothLog r d x ∂μ) - logValue μ d| ≤ C*(2*D)^α*(r^α/α) := by
  have hb := h.small_balls hD hd
  have hp := null_singleton hb h.exponent
  obtain ⟨hi,hu⟩ := cutoff_control hm.measurable hp hb h.exponent hr
  have hg := continuous_integrable h.compact (smooth_continuous hm hr)
  have hl : Integrable (fun x => Real.log (d x)) μ := by
    refine (hg.sub hi).congr (ae_of_all _ fun x => ?_)
    simp [smoothLog,cutoff]
  refine ⟨hl,?_⟩
  have hn : 0≤∫ x, cutoff r (d x) ∂μ :=
    integral_nonneg_of_ae (hp.mono fun _ hx => cutoff_nonneg hx)
  rw [logValue,←integral_sub hg hl]
  change |∫ x, cutoff r (d x) ∂μ| ≤ _
  rwa [abs_of_nonneg hn]

theorem small_radius (ha : 0<α) (C D : ℝ) {ε : ℝ} (he : 0<ε) :
    ∃ r : ℝ, 0<r ∧ C*D^α*(r^α/α)<ε ∧ C*(2*D)^α*(r^α/α)<ε := by
  have h (R : ℝ) : Tendsto (fun r : ℝ => C*R^α*(r^α/α)) (𝓝[>] 0) (𝓝 0) := by
    convert power_zero (C*R^α/α) ha using 1
    ext x
    ring
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  exact (hp.and
    (((h D).eventually (gt_mem_nhds he)).and ((h (2*D)).eventually (gt_mem_nhds he)))).exists

variable [PseudoMetricSpace X] {K : Set X} {d : X → ℂ → ℝ} {z : X → ℂ}

theorem log_kernel_continuous (hd : Continuous (Function.uncurry d)) (hr : 0<r) :
    Continuous (Function.uncurry (fun y => smoothLog r (d y))) :=
  (continuous_const.max hd).log fun _ => (hr.trans_le (le_max_left ..)).ne'

/-- Uniform in the observer, the parameter and its distance to the real axis
once a common bound D for the inverse distortions has been fixed. -/
theorem Cloud.uniform_log (h : Cloud L P A μ C α B) (hk : IsCompact K)
    (hc : Continuous (Function.uncurry d)) (hD : 0<D)
    (hd : ∀ y∈K, ∀ x, ‖x-z y‖≤D*d y x) (h0 : ∀ y∈K, d y (z y)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in L, ∀ y∈K, z y∈P i →
      |potential (P i).card (A i) (z y) (d y) - logValue μ (d y)| < ε := by
  have he : 0<ε/5 := by positivity
  obtain ⟨R,hR,hdist⟩ := h.count.distorted hD he
  obtain ⟨s,hs,_,hs'⟩ := small_radius h.exponent C D he
  let r := min s R
  have hr : 0 < r := lt_min hs hR
  have hb : C*(2*D)^α*(r^α/α)<ε/5 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hr.le (min_le_left _ _) h.exponent.le) h.exponent.le)
      (mul_nonneg h.pos.le (Real.rpow_nonneg (by positivity) _))) hs'
  have ht := h.uniform hk (log_kernel_continuous hc hr) he
  have hw := (h.cast_size.const_div_atTop |Real.log r|).eventually (gt_mem_nhds he)
  filter_upwards [hdist,h.sub,ht,hw] with i hh hi hu hn
  intro y hy hz
  have hm : Continuous (d y) := hc.comp (continuous_const.prodMk continuous_id)
  have h₁ := discrete_error_of_cutoff hz hD (hd y hy) (h0 y hy) hr
    (hh _ hz _ hi _ (hd y hy) r hr (min_le_right _ _))
  have h₂ := hu y hy
  have h₃ := (h.integral_error hD (hd y hy) hm hr).2
  change |average (P i).card (A i) (smoothLog r (d y)) - _| ≤ _ at h₁
  change |Real.log r|/((P i).card:ℝ)<ε/5 at hn
  rw [abs_le] at h₁ h₃
  rw [abs_lt] at h₂ ⊢
  constructor <;> linarith

end Frost

end Directions
