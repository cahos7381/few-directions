module

public import Directions.Reduction.Trace27OpenRect

/-!
# Continuous tests with separated support imply the open rectangle identity
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure ℝ} {γ : Measure ℝ} {a b c d : ℝ}

/-- A family of functions increasing to the indicator of (a,b). -/
def ramp (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 (n * max 0 (min (x - a) (b - x)))

theorem ramp_cont (a b : ℝ) (n : ℕ) : Continuous (ramp a b n) := by
  unfold ramp
  fun_prop

theorem ramp_pos (a b : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ ramp a b n x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))

theorem ramp_bound (a b : ℝ) (n : ℕ) (x : ℝ) : |ramp a b n x| ≤ 1 := by
  rw [abs_of_nonneg (ramp_pos _ _ _ _)]
  exact min_le_left _ _

theorem ramp_zero (a b : ℝ) (n : ℕ) {x : ℝ} (hx : x ∉ Ioo a b) : ramp a b n x = 0 := by
  have h : min (x - a) (b - x) ≤ 0 := by
    by_contra! h
    rw [lt_min_iff] at h
    exact hx ⟨sub_pos.mp h.1, sub_pos.mp h.2⟩
  rw [ramp, max_eq_left h, mul_zero, min_eq_right zero_le_one]

theorem ramp_support (a b : ℝ) (n : ℕ) : Function.support (ramp a b n) ⊆ Ioo a b :=
  fun _ hx => by_contra fun h => hx (ramp_zero a b n h)

theorem ramp_compact (a b : ℝ) (n : ℕ) : HasCompactSupport (ramp a b n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((ramp_support a b n).trans Ioo_subset_Icc_self)

theorem ramp_mono (a b x : ℝ) : Monotone (fun n => ramp a b n x) := by
  intro i j hij
  exact min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (le_max_left _ _))

theorem ramp_limit (a b x : ℝ) :
    Tendsto (fun n => ramp a b n x) atTop (𝓝 ((Ioo a b).indicator (1 : ℝ → ℝ) x)) := by
  apply EventuallyEq.tendsto
  by_cases hx : x ∈ Ioo a b
  · have h : 0 < max 0 (min (x - a) (b - x)) :=
      lt_max_of_lt_right (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / max 0 (min (x - a) (b - x)))
    filter_upwards [eventually_ge_atTop n] with m hm
    have hm' := (div_lt_iff₀ h).mp (hn.trans_le (Nat.cast_le.mpr hm))
    rw [indicator_of_mem hx, Pi.one_apply, ramp, min_eq_left hm'.le]
  · exact Eventually.of_forall fun n => (ramp_zero a b n hx).trans
      (indicator_of_notMem hx (1 : ℝ → ℝ)).symm

theorem ramp_integrable (γ : Measure ℝ) [IsFiniteMeasure γ] (a b : ℝ) (n : ℕ) :
    Integrable (ramp a b n) γ :=
  (integrable_const (μ := γ) (1 : ℝ)).mono' (ramp_cont a b n).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact ramp_bound _ _ _ _)

def rampMass (γ : Measure ℝ) (a b : ℝ) (n : ℕ) : ℝ := ∫ x, ramp a b n x ∂γ

theorem rampMass_limit (γ : Measure ℝ) [IsFiniteMeasure γ] (a b : ℝ) :
    Tendsto (rampMass γ a b) atTop (𝓝 (γ.real (Ioo a b))) := by
  rw [← integral_indicator_one measurableSet_Ioo]
  exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (ramp_cont a b n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact ramp_bound _ _ _ _)
    (ae_of_all _ (ramp_limit a b))

theorem rampMass_mono (γ : Measure ℝ) [IsFiniteMeasure γ] (a b : ℝ) :
    Monotone (rampMass γ a b) := by
  intro i j hij
  exact integral_mono (ramp_integrable _ _ _ _) (ramp_integrable _ _ _ _)
    (fun x => ramp_mono a b x hij)

theorem rampMass_pos (γ : Measure ℝ) (a b : ℝ) (n : ℕ) : 0 ≤ rampMass γ a b n :=
  integral_nonneg (ramp_pos a b n)


/-- Mixed moments for the continuous compactly supported tests that occur in
the local blowup formula. -/
def ContinuousMoments (P : Measure Ω) (Z : Ω → Measure ℝ) (γ : Measure ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, Continuous f → Continuous g → HasCompactSupport f → HasCompactSupport g →
    Apart (Function.support f) (Function.support g) →
    Integrable (fun ω => (∫ x, f x ∂Z ω) * (∫ x, g x ∂Z ω)) P ∧
    (∫ ω, (∫ x, f x ∂Z ω) * (∫ x, g x ∂Z ω) ∂P) = (∫ x, f x ∂γ) * (∫ x, g x ∂γ)

/-- This step uses monotone convergence of the nonnegative mixed forms rather
than any a priori bound on the second moment of the total mass. -/
theorem open_rect_moment [IsFiniteMeasure γ] [∀ ω, IsFiniteMeasure (Z ω)]
    (hZ : Measurable Z) (h : ContinuousMoments P Z γ) (ha : Apart (Ioo a b) (Ioo c d)) :
    (γ.prod γ) (Ioo a b ×ˢ Ioo c d) = squareMean P Z (Ioo a b ×ˢ Ioo c d) := by
  let F := fun (n : ℕ) (ω : Ω) => rampMass (Z ω) a b n * rampMass (Z ω) c d n
  have hf (n : ℕ) : Integrable (F n) P ∧
      (∫ ω, F n ω ∂P) = rampMass γ a b n * rampMass γ c d n :=
    h _ _ (ramp_cont a b n) (ramp_cont c d n) (ramp_compact _ _ _) (ramp_compact _ _ _)
      (ha.mono (ramp_support _ _ _) (ramp_support _ _ _))
  have hp (n : ℕ) : 0 ≤ᵐ[P] F n :=
    ae_of_all _ fun _ => mul_nonneg (rampMass_pos _ _ _ _) (rampMass_pos _ _ _ _)
  have hm : ∀ᵐ ω ∂P, Monotone (fun n => ENNReal.ofReal (F n ω)) := by
    apply ae_of_all
    intro ω i j hij
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (rampMass_mono _ _ _ hij) (rampMass_mono _ _ _ hij)
      (rampMass_pos _ _ _ _) (rampMass_pos _ _ _ _)
  have hl (ν : Measure ℝ) [IsFiniteMeasure ν] :
      Tendsto (fun n => ENNReal.ofReal (rampMass ν a b n * rampMass ν c d n)) atTop
        (𝓝 ((ν.prod ν) (Ioo a b ×ˢ Ioo c d))) := by
    rw [Measure.prod_prod]
    have hh := ENNReal.tendsto_ofReal ((rampMass_limit ν a b).mul (rampMass_limit ν c d))
    unfold Measure.real at hh
    rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (by finiteness)] at hh
    exact hh
  have ht := lintegral_tendsto_of_tendsto_of_monotone
    (f := fun n ω => ENNReal.ofReal (F n ω))
    (F := fun ω => (Z ω).prod (Z ω) (Ioo a b ×ˢ Ioo c d))
    (fun n => (hf n).1.aemeasurable.ennreal_ofReal) hm (ae_of_all _ fun ω => hl (Z ω))
  have he (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂P) =
      ENNReal.ofReal (rampMass γ a b n * rampMass γ c d n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n).1 (hp n), (hf n).2]
  simp_rw [he] at ht
  rw [squareMean, Measure.bind_apply (measurableSet_Ioo.prod measurableSet_Ioo)
    (measurable_square hZ).aemeasurable]
  exact tendsto_nhds_unique (hl γ) ht

theorem continuous_trim_moments [IsFiniteMeasure γ] [∀ ω, IsFiniteMeasure (Z ω)]
    [NullSingletonClass γ] (hZ : Measurable Z) (h : ContinuousMoments P Z γ)
    (ha : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω)) :
    SecondMoments P (trim Z) γ := by
  have : ∀ ω, IsFiniteMeasure (trim Z ω) := trim_finite
  have hZ' : Measurable (trim Z) := hZ.indicator (measurable_hasPair hZ)
  have ha' : ∀ᵐ ω ∂P, NullSingletonClass (trim Z ω) := by
    filter_upwards [ha] with ω hw
    by_cases hp : ω ∈ {ω | HasPair (Z ω)}
    · rw [trim, indicator_of_mem hp]; exact hw hp
    · rw [trim, indicator_of_notMem hp]; exact ⟨fun _ => rfl⟩
  have he : γ.prod γ = squareMean P (trim Z) := by
    apply ext_open_apart (self_prod_diagonal γ) (squareMean_diagonal hZ' ha')
    intro i j k l hh
    apply (squareMean_rect hZ' measurableSet_Ioo measurableSet_Ioo).mpr
    obtain ⟨hi, h₀⟩ := (squareMean_rect hZ measurableSet_Ioo measurableSet_Ioo).mp
      (open_rect_moment hZ h hh)
    have eq : (fun ω => (Z ω).real (Ioo i j) * (Z ω).real (Ioo k l)) =ᵐ[P]
        fun ω => (trim Z ω).real (Ioo i j) * (trim Z ω).real (Ioo k l) := by
      apply ae_of_all
      intro ω
      dsimp only
      by_cases hp : ω ∈ {ω | HasPair (Z ω)}
      · rw [trim, indicator_of_mem hp]
      · rw [trim, indicator_of_notMem hp, product_zero_of_not_pair hp hh]
        simp
    exact ⟨hi.congr eq, (integral_congr_ae eq).symm.trans h₀⟩
  intro s t hs ht
  exact (squareMean_rect hZ' hs ht).mp (by rw [he])


theorem continuous_contradiction [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    [NullSingletonClass γ] [∀ ω, IsFiniteMeasure (Z ω)]
    {L : ℝ} (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ)
    (hZ : Measurable Z) (h : ContinuousMoments P Z γ)
    (ht : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω) ∧ IntervalTests L (Z ω)) :
    False := by
  have : ∀ ω, IsFiniteMeasure (trim Z ω) := trim_finite
  exact mixed_contradiction hd hm hl
    (continuous_trim_moments hZ h (ht.mono fun _ hw hp => (hw hp).1))
    ((trim_good ht).mono fun _ hw => hw.2)

/-- Entry point for the inverse-radius law and a random weak trace.
The atomlessness and interval assumptions on samples are needed only on
the event that a sample carries positive mass on distinct pairs. -/
theorem trace_contradiction [IsProbabilityMeasure P] [∀ ω, IsFiniteMeasure (Z ω)]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {k L : ℝ}
    [NullSingletonClass (radial k ρ)]
    (hz : ρ {0} = 0) (hi : Integrable (fun x : ℝ => |x|⁻¹) ρ)
    (hk : 0 < k) (hm : MinAtZero (radial k ρ)) (hl : L ≤ 3 / 2 * k)
    (hZ : Measurable Z) (h : ContinuousMoments P Z (radial k ρ))
    (ht : ∀ᵐ ω ∂P, HasPair (Z ω) → NullSingletonClass (Z ω) ∧ IntervalTests L (Z ω)) :
    False := by
  have : IsFiniteMeasure (radial k ρ) := radial_finite hi
  have hr := radial_radius hz hk.le
  exact continuous_contradiction (by rwa [hr]) hm (by rwa [hr]) hZ h ht

end Trace
end Directions
