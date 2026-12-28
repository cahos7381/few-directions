module

public import Directions.Reduction.Trace27Countable

/-!
# Weak convergence of laws and passage of the interval test to the trace
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {γ : Measure ℝ} {L R : ℝ} {γs : ℕ → Measure ℝ} {Ls : ℕ → ℝ}

/-- Bounded weak convergence in a form using no auxiliary topology on laws.
Testing functions with absolute value at most one is sufficient. -/
def WeakLine (γs : ℕ → Measure ℝ) (γ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
    Tendsto (fun j => ∫ x, f x ∂γs j) atTop (𝓝 (∫ x, f x ∂γ))

theorem WeakLine.total (hw : WeakLine γs γ) :
    Tendsto (fun j => mass (γs j)) atTop (𝓝 (mass γ)) := by
  have h := hw (fun _ => 1) continuous_const (fun _ => by norm_num)
  simpa only [integral_const, smul_eq_mul, mul_one, mass] using h

theorem WeakLine.inBox [IsFiniteMeasure γ]
    (hw : WeakLine γs γ) (hb : ∀ j, InBox (γs j) R) : InBox γ R := by
  let f := fun x : ℝ => min 1 (max 0 (|x| - R))
  have hf : Continuous f := by unfold f; fun_prop
  have hp (x : ℝ) : 0 ≤ f x := le_min zero_le_one (le_max_left _ _)
  have h₁ (x : ℝ) : |f x| ≤ 1 := by
    rw [abs_of_nonneg (hp x)]
    exact min_le_left _ _
  have hi : Integrable f γ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h₁ x)
  have hz (j : ℕ) : (∫ x, f x ∂γs j) = 0 := by
    have he : f =ᵐ[γs j] (fun _ => 0) := by
      filter_upwards [hb j] with x hx
      dsimp [f]
      rw [max_eq_left (sub_nonpos.mpr (abs_le.mpr hx)), min_eq_right zero_le_one]
    rw [integral_congr_ae he, integral_zero]
  have he : (∫ x, f x ∂γ) = 0 :=
    tendsto_nhds_unique (hw f hf h₁) (EventuallyEq.tendsto (Eventually.of_forall hz))
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp) hi).mp he] with x hx
  apply abs_le.mp
  by_contra! hh
  have hpos : 0 < f x := lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr hh))
  exact hpos.ne' hx

theorem rampMass_le (γ : Measure ℝ) [IsFiniteMeasure γ] (a b : ℝ) (n : ℕ) :
    rampMass γ a b n ≤ γ.real (Ioo a b) :=
  (rampMass_mono γ a b).ge_of_tendsto (rampMass_limit γ a b) n

theorem WeakLine.open_lower [IsFiniteMeasure γ] [∀ j, IsFiniteMeasure (γs j)]
    (hw : WeakLine γs γ) {a b m : ℝ} (hm : m < γ.real (Ioo a b)) :
    ∀ᶠ j in atTop, m < (γs j).real (Ioo a b) := by
  obtain ⟨n, hn⟩ := ((rampMass_limit γ a b).eventually (eventually_gt_nhds hm)).exists
  have he := (hw _ (ramp_cont a b n) (ramp_bound _ _ _)).eventually (eventually_gt_nhds hn)
  exact he.mono fun _ hh => hh.trans_le (rampMass_le _ _ _ _)

theorem upper_tail_eq [IsFiniteMeasure γ] (x : ℝ) :
    γ.real (Ioi x) = mass γ - lineCDF γ x := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic]
  rfl

theorem WeakLine.cdf [IsFiniteMeasure γ] [NullSingletonClass γ]
    [∀ j, IsFiniteMeasure (γs j)] (hw : WeakLine γs γ)
    (hB : InBox γ R) : WeakCDF γs γ := by
  intro x
  have hlo : γ.real (Ioo (-R - 1) x) = lineCDF γ x := by
    have he : Ioo (-R - 1) x =ᵐ[γ] Iio x := by
      filter_upwards [hB] with z hz
      exact and_iff_right (show -R - 1 < z by linarith [hz.1])
    exact measureReal_congr (he.trans Iio_ae_eq_Iic)
  have hhi : γ.real (Ioo x (R + 1)) = mass γ - lineCDF γ x := by
    rw [← upper_tail_eq]
    apply measureReal_congr
    filter_upwards [hB] with z hz
    exact and_iff_left (show z < R + 1 by linarith [hz.2])
  rw [tendsto_order]
  constructor
  · intro m hm
    rw [← hlo] at hm
    exact (hw.open_lower hm).mono fun j h => h.trans_le
      (measureReal_mono (fun z hz => hz.2.le))
  intro m hm
  obtain ⟨v, hv, hv'⟩ := exists_between hm
  have hu := hw.open_lower (show mass γ - v < γ.real (Ioo x (R + 1)) by rw [hhi]; linarith)
  have ht := hw.total.eventually (eventually_lt_nhds
    (show mass γ < mass γ + (m-v) by linarith))
  filter_upwards [hu, ht] with j hj htj
  have hh := hj.trans_le (measureReal_mono (μ := γs j)
    (show Ioo x (R+1) ⊆ Ioi x from fun z hz => hz.1))
  rw [upper_tail_eq] at hh
  linarith

theorem weak_interval_limit [IsFiniteMeasure γ] [NullSingletonClass γ]
    [∀ j, IsFiniteMeasure (γs j)]
    (hw : WeakLine γs γ) (hb : ∀ j, InBox (γs j) R)
    (hl : Tendsto Ls atTop (𝓝 L)) (h : ∀ j, RationalTests (Ls j) (γs j)) :
    IntervalTests L γ := by
  have hB := hw.inBox hb
  exact interval_tests_limit (hw.cdf hB) hB hb hl h


/-- Weak realizability by ordinary slices. This only uses a choice for a
single limiting law, never a measurable choice of realizing sequences. -/
def Realized (L : ℝ) (γ : Measure ℝ) : Prop :=
  ∃ (γs : ℕ → Measure ℝ) (Ls : ℕ → ℝ) (R : ℝ),
    (∀ j, IsFiniteMeasure (γs j)) ∧ WeakLine γs γ ∧ (∀ j, InBox (γs j) R) ∧
    Tendsto Ls atTop (𝓝 L) ∧ ∀ j, RationalTests (Ls j) (γs j)

theorem Realized.interval [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : Realized L γ) : IntervalTests L γ := by
  obtain ⟨γs, Ls, R, hi, hw, hb, hl, ht⟩ := h
  exact weak_interval_limit hw hb hl ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Measure ℝ}

theorem realized_contradiction [IsProbabilityMeasure P] [∀ ω, IsFiniteMeasure (Z ω)]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {k : ℝ} [NullSingletonClass (radial k ρ)]
    (hz : ρ {0} = 0) (hi : Integrable (fun x : ℝ => |x|⁻¹) ρ)
    (hk : 0 < k) (hm : MinAtZero (radial k ρ)) (hl : L ≤ 3 / 2 * k)
    (hZ : Measurable Z) (h : ContinuousMoments P Z (radial k ρ))
    (ht : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω) ∧ Realized L (Z ω)) :
    False := by
  apply trace_contradiction hz hi hk hm hl hZ h
  filter_upwards [ht] with ω hw
  intro hp
  obtain ⟨ha, hr⟩ := hw hp
  exact ⟨ha, hr.interval⟩

end Trace
end Directions
