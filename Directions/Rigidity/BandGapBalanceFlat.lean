module

public import Directions.Rigidity.BandGapBalanceSwap

/-!
# Every symmetric power tangent of an atomless angle measure is flat almost everywhere
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

def WindowPositive (γ : Measure ℝ) (v : ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < window γ v r

def SignedPower (γ : Measure ℝ) (v β : ℝ) :=
  WindowPositive γ v ∧ ∀ t : ℝ, 0 < t → ∀ b : Bool,
    Tendsto (fun r => side γ v b (t*r) / window γ v r) (𝓝[>] 0) (𝓝 (t^β / 2))

def FlatAngle (γ : Measure ℝ) (v : ℝ) :=
  WindowPositive γ v ∧ ∀ t : ℝ, 0 < t → ∀ b : Bool,
    Tendsto (fun r => side γ v b (t*r) / window γ v r) (𝓝[>] 0) (𝓝 (t / 2))

theorem superlinear_fast (h : SignedPower γ v β) (hb : 1 < β) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), FastCenter γ v r := by
  have he : 1 < (2:ℝ)^β / 2 := by
    have hs := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hb
    rw [Real.rpow_one] at hs
    linarith
  unfold FastCenter
  refine eventually_all.mpr fun b => ?_
  filter_upwards [h.1, (h.2 2 (by norm_num) b).eventually_const_lt he] with r hr hh
  exact (one_lt_div hr).mp hh

theorem sublinear_slow (h : SignedPower γ v β) (hb : β < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), SlowCenter γ v r := by
  have he : (2:ℝ)^β / 2 < 1 := by
    have hs := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hb
    rw [Real.rpow_one] at hs
    linarith
  unfold SlowCenter
  refine eventually_all.mpr fun b => ?_
  filter_upwards [h.1, (h.2 2 (by norm_num) b).eventually_lt_const he] with r hr hh
  exact (div_lt_one hr).mp hh

theorem exceptional_power_countable (γ : Measure ℝ) :
    {v | ∃ β, SignedPower γ v β ∧ β ≠ 1}.Countable := by
  refine ((fast_countable γ).union (slow_countable γ)).mono ?_
  rintro v ⟨β,h,hb⟩
  rcases hb.lt_or_gt with hlt|hgt
  · exact Or.inr (sublinear_slow h hlt)
  exact Or.inl (superlinear_fast h hgt)

theorem flat_of_signed_power [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, ∃ β, SignedPower γ v β) : ∀ᵐ v ∂γ, FlatAngle γ v := by
  have he : ∀ᵐ v ∂γ, ¬ ∃ β, SignedPower γ v β ∧ β ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using (exceptional_power_countable γ).measure_zero γ
  filter_upwards [h,he] with v hv hn
  obtain ⟨β,hβ⟩ := hv
  have hb : β = 1 := by_contra fun hh => hn ⟨β,hβ,hh⟩
  subst β
  exact ⟨hβ.1,fun t ht b => by simpa only [Real.rpow_one] using hβ.2 t ht b⟩

end BandGap

end Directions
