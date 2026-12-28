module

public import Directions.Reduction.Trace27Normalize

/-!
# The endpoint cap follows from one-sided half-mass tests on small intervals
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {γ p α : Measure ℝ} {L x δ : ℝ}

/-- The potential of a finite-moment law is Lipschitz, even before any
boundedness of its support has been established. -/
theorem potential_shift [IsFiniteMeasure γ] (hi : Integrable (fun z : ℝ => z) γ)
    (x y : ℝ) : value γ x ≤ mass γ * |x - y| + value γ y := by
  have hi' (u : ℝ) : Integrable (fun z : ℝ => |u - z|) γ :=
    ((integrable_const u).sub hi).abs
  have h := integral_mono (hi' x) ((integrable_const |x - y|).add (hi' y))
    (fun z => abs_sub_le x y z)
  simp only [Pi.add_apply] at h
  rw [MeasureTheory.integral_add (integrable_const _) (hi' y), integral_const, smul_eq_mul] at h
  exact h

theorem potential_integrable [IsFiniteMeasure γ] [IsFiniteMeasure α]
    (hi : Integrable (fun z : ℝ => z) γ) (hi' : Integrable (fun z : ℝ => z) α) :
    Integrable (value γ) α := by
  apply ((hi'.abs.const_mul (mass γ)).add (integrable_const (value γ 0))).mono'
    value_sm.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (value_nonneg _ _)]
  simpa only [sub_zero, Pi.add_apply] using potential_shift hi z 0

theorem small_energy [IsFiniteMeasure p] (hi : Integrable (fun z : ℝ => z) p)
    (hr : ∀ᵐ z ∂p, |x - z| ≤ δ) : energy p p ≤ mass p * (mass p * (2 * δ)) := by
  have huv : ∀ᵐ u ∂p, value p u ≤ mass p * (2 * δ) := by
    filter_upwards [hr] with u hu
    have hi' : Integrable (fun z : ℝ => |u - z|) p := ((integrable_const u).sub hi).abs
    have h := integral_mono_ae hi' (integrable_const (2 * δ)) (hr.mono fun z hz => by
      change |u - z| ≤ 2 * δ
      linarith only [abs_sub_le u x z, (abs_sub_comm u x).trans_le hu, hz])
    rw [integral_const, smul_eq_mul] at h
    exact h
  have he := integral_mono_ae (potential_integrable hi hi) (integrable_const _) huv
  rw [integral_const, smul_eq_mul] at he
  exact he

theorem nearby_energy [IsFiniteMeasure α] [IsFiniteMeasure γ]
    (hi : Integrable (fun z : ℝ => z) γ) (hα : α ≤ γ)
    (hr : ∀ᵐ z ∂α, |x - z| ≤ δ) :
    mass α * (value γ x - mass γ * δ) ≤ energy α γ := by
  have hv : ∀ᵐ z ∂α, value γ x - mass γ * δ ≤ value γ z := by
    filter_upwards [hr] with z hz
    linarith only [potential_shift hi x z,
      mul_le_mul_of_nonneg_left hz (mass_pos γ)]
  have he := integral_mono_ae (integrable_const _) (potential_integrable hi
    (hi.mono_measure hα)) hv
  rw [integral_const, smul_eq_mul] at he
  exact he

/-- The candidate submeasure need only have mass half the interval.
No argument at the endpoint proportion 1 is needed. -/
theorem nearby_cap [IsFiniteMeasure γ] [IsFiniteMeasure p]
    (hi : Integrable (fun z : ℝ => z) γ) (hd : 0 ≤ δ) (hp : p ≤ γ)
    (hm : 0 < mass p) (hr : ∀ᵐ z ∂p, |x - z| ≤ δ)
    (h : PassAt L γ p 0 (mass p / 2)) :
    value γ x ≤ L + 3 * mass γ * δ := by
  obtain ⟨α, hα, ht, he⟩ := h
  rw [add_zero] at hα he
  have : IsFiniteMeasure α := isFiniteMeasure_of_le p hα
  have h₁ := nearby_energy hi (hα.trans hp) (hr.filter_mono (ae_mono hα))
  rw [ht] at h₁
  have h₂ := small_energy (hi.mono_measure hp) hr
  have hm' : mass p ≤ mass γ := ENNReal.toReal_mono (by finiteness) (hp univ)
  have h₃ : energy 0 0 = 0 := integral_zero_measure _
  rw [h₃] at he
  apply le_of_mul_le_mul_left _ hm
  linarith only [h₁, h₂, he, energy_nonneg α (p - α),
    mul_le_mul_of_nonneg_left hm' (mul_nonneg hm.le hd)]

theorem rational_support (γ : Measure ℝ) [IsFiniteMeasure γ] :
    ∀ᵐ x ∂γ, ∀ a b : ℚ, x ∈ Ioo (a : ℝ) b → 0 < mass (γ.restrict (Ioo (a : ℝ) b)) := by
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  by_cases h : γ (Ioo (a : ℝ) b) = 0
  · have hn : ∀ᵐ x ∂γ, x ∉ Ioo (a : ℝ) b := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using h
    exact hn.mono fun _ he hm => (he hm).elim
  · apply ae_of_all
    intro x _
    rw [mass, measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos h (by finiteness)

theorem cap_of_local_tests [IsFiniteMeasure γ]
    (hi : Integrable (fun z : ℝ => z) γ)
    (h : ∀ a b : ℚ, a < b → PassAt L γ (γ.restrict (Ioo (a : ℝ) b)) 0
      (mass (γ.restrict (Ioo (a : ℝ) b)) / 2)) :
    ∀ᵐ x ∂γ, value γ x ≤ L := by
  filter_upwards [rational_support γ] with x hx
  by_contra! hbad
  let δ := (value γ x - L) / (3 * mass γ + 1)
  have hm := mass_pos γ
  have hd : 0 < δ := div_pos (sub_pos.mpr hbad) (by positivity)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have hab : a < b := by exact_mod_cast ha'.trans hb
  have hr : ∀ᵐ z ∂γ.restrict (Ioo (a : ℝ) b), |x - z| ≤ δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [abs_sub_le_iff]
    constructor <;> linarith only [ha, hb', hz.1, hz.2]
  have hh := nearby_cap hi hd.le Measure.restrict_le_self (hx a b ⟨ha', hb⟩) hr (h a b hab)
  have he : δ * (3 * mass γ + 1) = value γ x - L := div_mul_cancel₀ _ (by positivity)
  linarith only [hd, he, hh]

/-- Signed-cut tests restricted to two bounded open intervals, including an
empty second interval. The proportion can be strictly between zero and one. -/
def IntervalTests (L : ℝ) (γ : Measure ℝ) : Prop :=
  ∀ a b c d : ℝ, Disjoint (Ioo a b) (Ioo c d) → ∀ r ∈ Ioo (0 : ℝ) 1,
    PassAt L γ (γ.restrict (Ioo a b)) (γ.restrict (Ioo c d))
      (r * (mass (γ.restrict (Ioo a b)) + mass (γ.restrict (Ioo c d))))

theorem cap_of_intervals [IsFiniteMeasure γ] (hd : 0 < radius γ)
    (h : IntervalTests L γ) : ∀ᵐ x ∂γ, value γ x ≤ L := by
  apply cap_of_local_tests (integrable_coordinate hd)
  intro a b _
  have hh := h a b 0 0 (by simp) (1 / 2) (by constructor <;> norm_num)
  simp only [Ioo_self, Measure.restrict_empty, show mass 0 = 0 by simp [mass], add_zero] at hh
  rw [div_mul_eq_mul_div, one_mul] at hh
  exact hh


theorem bounded_of_cap [IsFiniteMeasure γ] (hd : 0 < radius γ)
    (hc : ∀ᵐ x ∂γ, value γ x ≤ L) : ∃ a b : ℝ, ∀ᵐ x ∂γ, a < x ∧ x < b := by
  have hm := mass_pos_of_radius hd
  refine ⟨(first γ - L) / mass γ - 1, (L + first γ) / mass γ + 1, ?_⟩
  filter_upwards [hc] with x hx
  have hv := abs_sub_le_iff.mp ((value_jensen (integrable_coordinate hd) x).trans hx)
  have h₁ : (first γ - L) / mass γ ≤ x := by
    rw [div_le_iff₀ hm, mul_comm x (mass γ)]
    linarith only [hv.2]
  have h₂ : x ≤ (L + first γ) / mass γ := by
    rw [le_div_iff₀ hm, mul_comm x (mass γ)]
    linarith only [hv.1]
  constructor <;> linarith only [h₁, h₂]

theorem tails_of_intervals [IsFiniteMeasure γ] (hd : 0 < radius γ)
    (h : IntervalTests L γ) : TailTests L γ := by
  obtain ⟨a, b, hab⟩ := bounded_of_cap hd (cap_of_intervals hd h)
  intro x y hx hy r hr
  have hp : γ.restrict (Ioi x) = γ.restrict (Ioo x b) := by
    apply Measure.restrict_congr_set
    filter_upwards [hab] with z hz
    exact (and_iff_left hz.2).symm
  have hn : γ.restrict (Iio y) = γ.restrict (Ioo a y) := by
    apply Measure.restrict_congr_set
    filter_upwards [hab] with z hz
    exact (and_iff_right hz.1).symm
  rw [hp, hn]
  apply h _ _ _ _ _ _ hr
  exact Set.disjoint_left.mpr fun _ hz hw => (not_lt.mpr (hy.trans hx)) (hz.1.trans hw.2)

/-- A finite atomless law with equal positive and negative masses cannot
satisfy all the bounded-interval tests at or below the 3/2 threshold.
No separate support bound or endpoint estimate is required. -/
theorem no_interval_tests [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ)
    (hbal : mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)))
    (hl : L ≤ 3 / 2 * radius γ) :
    ¬IntervalTests L γ := by
  intro h
  exact no_tail_tests hd hbal (cap_of_intervals hd h) hl (tails_of_intervals hd h)

end Trace
end Directions
