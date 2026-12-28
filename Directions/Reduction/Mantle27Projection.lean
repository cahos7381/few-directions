module

public import Directions.Reduction.Mantle27Energy
public import Directions.Reduction.Mantle27Flux

/-!
# Total variation control for an optimal real projection
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν σ : Measure Ω}
    {u g ρ : Ω → ℝ} {c : ℝ}

/-- The signed error relative to a cap splits into a density error and a residual
measure. This works without mutual singularity of the two parts. -/
theorem split_density (ig : Integrable g ν)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[μ] ρ)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ) :
    Integrable (fun x => g x * ρ x) μ ∧
    (∫ x, |g x| ∂ν) = (∫ x, |g x * ρ x| ∂μ) + ∫ x, |g x| ∂σ := by
  subst ν
  have h := ig.mono_measure (Measure.le_add_right le_rfl)
  have h' := ig.mono_measure (Measure.le_add_left le_rfl)
  have he : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · apply ((integrable_withDensity_iff_integrable_smul' hρ.ennreal_ofReal he).mp h).congr
    filter_upwards [hn] with x hx
    rw [smul_eq_mul,ENNReal.toReal_ofReal hx,mul_comm]
  rw [integral_add_measure h.abs h'.abs,
    integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal he]
  congr 1
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [smul_eq_mul,ENNReal.toReal_ofReal hx,abs_mul,abs_of_nonneg hx,mul_comm]

variable [SFinite μ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Ω → Ω → ℝ} {w : ι → Ω → ℝ} {a R : ℝ}

/-- Abstract form of the approximation and error estimates on the real line.
The kernel acts on the entire extension of the potential, while the cap can be
supported on a strict subset. -/
structure Recovery (μ : Measure Ω) (u g : Ω → ℝ)
    (l : Filter ι) (F : ι → Ω → Ω → ℝ) (w : ι → Ω → ℝ) (a R : ℝ) : Prop where
  symmetric : ∀ᶠ t in l, ∀ x y, F t x y = F t y x
  positive : ∀ᶠ t in l, ∀ x y, 0 ≤ F t x y
  valid : ∀ᶠ t in l, Integrable (action (F t) u) (μ.prod μ)
  integrable : ∀ᶠ t in l, Integrable (w t) μ
  converge : Tendsto (fun t => ∫ x, |w t x - g x| ∂μ) l (𝓝 0)
  residual : ∀ᶠ t in l, (∫ x, |flux μ (F t) u x + a * w t x| ∂μ) ≤ R

theorem Aligned.variation_bound (ha : Aligned ν u g c)
    (hu : Measurable u) (hg : Measurable g) (ig : Integrable g ν)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[μ] ρ)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ)
    (hr : Recovery μ u (fun x => g x * ρ x) l F w a R) :
    a * (∫ x, |g x| ∂ν) ≤ R + a * ∫ x, |g x| ∂σ := by
  have hac : μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≪ ν := by
    rw [hν]
    exact Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  obtain ⟨ih,h⟩ := split_density ig hρ hn hν
  rw [h,mul_add]
  exact add_le_add_left ((ha.withDensity hρ hn hac).flux_bound_limit hu (hg.mul hρ) ih
    hr.symmetric hr.positive hr.valid hr.integrable hr.converge hr.residual) _

variable {f r v : Ω → ℝ} {K : Ω → Ω → ℝ} {B : ℝ}

/-- A measurable fraction of a finite cap. -/
structure Fraction (ν : Measure Ω) (f : Ω → ℝ) : Prop where
  measurable : Measurable f
  valid : ∀ᵐ x ∂ν, f x ∈ Icc (0:ℝ) 1

theorem Fraction.box (hf : Fraction ν f) : Box ν f := by
  refine ⟨hf.measurable, ?_⟩
  filter_upwards [hf.valid] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

theorem Fraction.complement (hf : Fraction ν f) :
    Fraction ν (fun x => 1 - f x) := by
  refine ⟨measurable_const.sub hf.measurable, ?_⟩
  filter_upwards [hf.valid] with x hx
  exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem Fraction.nonneg (hf : Fraction ν f) : 0 ≤ᵐ[ν] f :=
  hf.valid.mono fun _ hx => hx.1

variable [IsFiniteMeasure ν]

theorem Fraction.integrable (hf : Fraction ν f) : Integrable f ν :=
  Integrable.of_bound hf.measurable.aestronglyMeasurable 1 hf.box.bound

theorem optimum_threshold (ik : Integrable (Function.uncurry K) (ν.prod ν))
    (hs : ∀ x y, K x y = K y x) (iv : Integrable v ν)
    (hf : Fraction ν f)
    (hmax : ∀ d : Ω → ℝ, Transfer ν f (fun x => 1-f x) d →
      objective ν K v (fun x => f x + d x) ≤ objective ν K v f)
    (he : marginal ν K v f =ᵐ[ν] u) (hu : Measurable u)
    (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ B) :
    ∃ c : ℝ, Threshold ν f (fun x => 1-f x) u c := by
  have hh := hf.complement
  have hm := objective_stationary ik hs iv hf.box hh.box hf.nonneg hh.nonneg hmax
  exact (hm.congr he).threshold hu hb hf.measurable hh.measurable
    hf.integrable hh.integrable hf.nonneg hh.nonneg

/-- The optimizer is saturated whenever the unused cap does not charge its
threshold level. This implication also applies to non-real projections. -/
theorem optimum_saturated (ik : Integrable (Function.uncurry K) (ν.prod ν))
    (hs : ∀ x y, K x y = K y x) (iv : Integrable v ν)
    (hf : Fraction ν f)
    (hmax : ∀ d : Ω → ℝ, Transfer ν f (fun x => 1-f x) d →
      objective ν K v (fun x => f x + d x) ≤ objective ν K v f)
    (he : marginal ν K v f =ᵐ[ν] u) (hu : Measurable u)
    (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ B)
    (hz : ∀ c, Threshold ν f (fun x => 1-f x) u c →
      ∀ᵐ x ∂ν, u x = c → f x = 1) :
    ∃ c : ℝ, f =ᵐ[ν] {x | c ≤ u x}.indicator (fun _ => 1) := by
  obtain ⟨c,hc⟩ := optimum_threshold ik hs iv hf hmax he hu hb
  refine ⟨c, ?_⟩
  have h : ∀ᵐ x ∂ν, u x = c → 1 - f x = 0 := by
    filter_upwards [hz c hc] with x hx h
    rw [hx h,sub_self]
  have h₀ : (f + fun x => 1 - f x) = fun _ => 1 := by
    ext x
    simp
  have h' := hc.saturated hf.nonneg hf.complement.nonneg h
  rwa [h₀] at h'

/-- Main real-projection comparison. The cap `ν` splits as a density plus the
error measure `σ`. A priori the optimizer and the desired fraction `r` may both
use that error measure; no mollification of it in total variation is assumed. -/
theorem optimum_variation_bound [IsFiniteMeasure σ]
    (ik : Integrable (Function.uncurry K) (ν.prod ν))
    (hs : ∀ x y, K x y = K y x) (iv : Integrable v ν)
    (hf : Fraction ν f) (hr : Fraction ν r)
    (hmax : ∀ d : Ω → ℝ, Transfer ν f (fun x => 1-f x) d →
      objective ν K v (fun x => f x + d x) ≤ objective ν K v f)
    (he : marginal ν K v f =ᵐ[ν] u) (hu : Measurable u)
    (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ B)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[μ] ρ)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ)
    (ha : 0 ≤ a)
    (hrec : Recovery μ u (fun x => (f x - r x) * ρ x) l F w a R) :
    a * (∫ x, |f x - r x| ∂ν) ≤ R + a * σ.real univ := by
  obtain ⟨c,hc⟩ := optimum_threshold ik hs iv hf hmax he hu hb
  have hg : ∀ᵐ x ∂ν, -(1-f x) ≤ f x - r x ∧ f x - r x ≤ f x := by
    filter_upwards [hr.valid] with x hx
    simpa only [neg_sub] using
      And.intro (sub_le_sub_left hx.2 (f x)) (sub_le_self (f x) hx.1)
  have hi := hf.integrable.sub' hr.integrable
  have h := (hc.aligned hg).variation_bound hu (hf.measurable.sub hr.measurable) hi hρ hn hν hrec
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ ha) _)
  have hσ : σ ≤ ν := by
    rw [hν]
    exact Measure.le_add_left le_rfl
  have h₀ : ∀ᵐ x ∂σ, |f x - r x| ≤ 1 := by
    apply (Measure.absolutelyContinuous_of_le hσ).ae_le
    filter_upwards [hf.valid,hr.valid] with x hx hy
    exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  have h₁ := integral_mono_ae (hi.mono_measure hσ).abs (integrable_const (1:ℝ)) h₀
  simpa only [integral_const,smul_eq_mul,mul_one] using h₁

end Directions.Mantle
