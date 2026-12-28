module

public import Directions.Reduction.SlabRanks

/-!
# Rank laws of the two sides of a centered slice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}
variable {f g : ℝ → ℝ}

/-- The law of the quantiles with ranks in (t,1], with mass (1-t)/2. -/
def Law (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ h : ℝ → ℝ, Continuous h → 2 * (∫ x, h x ∂μ) = ∫ u, h (f u) ∂ranks t

theorem law_mass (h : Law μ f t) (ht : t ≤ 1) : mass μ = (1 - t) / 2 := by
  have hh := h (fun _ => 1) continuous_const
  have hm : (ranks t).real Set.univ = 1 - t := by
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr ht)]
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, hm] at hh
  unfold mass
  linarith

theorem law_first (h : Law μ f t) (ht : t ≤ 1) :
    2 * first μ = ∫ u in t..1, f u := by
  rw [intervalIntegral.integral_of_le ht]
  exact h (fun x => x) continuous_id

theorem law_energy [IsFiniteMeasure μ] (hμ : Bounded μ) (h : Law μ f t) :
    4 * energy μ μ = ∫ u, ∫ v, |f u - f v| ∂ranks t ∂ranks t := by
  have h1 := h (value μ) (value_continuous hμ)
  have h2 : ∀ u, 2 * value μ (f u) = ∫ v, |f u - f v| ∂ranks t :=
    fun u => h (fun x => |f u - x|) (by fun_prop)
  simp_rw [← h2]
  rw [MeasureTheory.integral_const_mul, ← h1]
  unfold energy
  ring

theorem law_positive [IsFiniteMeasure μ] (hμ : Bounded μ)
    (h : Law μ f t) (hf : Monotone f) (ht : t ≤ 1) :
    2 * energy μ μ = ∫ u in t..1, (2 * u - 1 - t) * f u := by
  have hh := law_energy hμ h
  rw [ranks_energy hf ht] at hh
  linarith

theorem law_negative [IsFiniteMeasure μ] (hμ : Bounded μ)
    (h : Law μ (fun u => -f u) t) (hf : Monotone f) (ht : t ≤ 1) :
    2 * energy μ μ = ∫ u in t..1, (2 * u - 1 - t) * f u := by
  have hh := law_energy hμ h
  simp_rw [neg_sub_neg, abs_sub_comm (f _) (f _)] at hh
  rw [ranks_energy hf ht] at hh
  linarith

theorem forward [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hp : Within μ a (3 / 2))
    (hn : Within ν (-3 / 2) b) (hab : b ≤ a) (hμ : Bounded μ) (hν : Bounded ν) :
    energy μ ν = first μ * mass ν - mass μ * first ν := by
  have hh : value ν =ᵐ[μ] (fun x => x * mass ν - first ν) := by
    filter_upwards [hp] with x hx
    have eq : (fun y => |x - y|) =ᵐ[ν] (fun y => x - y) :=
      hn.mono fun _ hy => abs_of_nonneg (sub_nonneg.mpr (hy.2.trans (hab.trans hx.1)))
    unfold value first mass
    rw [integral_congr_ae eq, MeasureTheory.integral_sub (integrable_const x) (moment_integrable hν),
      integral_const, smul_eq_mul, mul_comm]
  unfold energy
  rw [integral_congr_ae hh, MeasureTheory.integral_sub ((moment_integrable hμ).mul_const _)
    (integrable_const _), integral_mul_const, integral_const, smul_eq_mul]
  rfl

theorem backward [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hp : Within μ a (3 / 2))
    (hn : Within ν (-3 / 2) b) (hab : b ≤ a) (hμ : Bounded μ) (hν : Bounded ν) :
    energy ν μ = first μ * mass ν - mass μ * first ν := by
  have hh : value μ =ᵐ[ν] (fun y => first μ - mass μ * y) := by
    filter_upwards [hn] with y hy
    have eq : (fun x => |y - x|) =ᵐ[μ] (fun x => x - y) :=
      hp.mono fun x hx => (abs_sub_comm y x).trans
        (abs_of_nonneg (sub_nonneg.mpr (hy.2.trans (hab.trans hx.1))))
    unfold value first mass
    rw [integral_congr_ae eq, MeasureTheory.integral_sub (moment_integrable hμ) (integrable_const y),
      integral_const, smul_eq_mul]
  unfold energy
  rw [integral_congr_ae hh, MeasureTheory.integral_sub (integrable_const _)
    ((moment_integrable hν).const_mul _), MeasureTheory.integral_const_mul,
      integral_const, smul_eq_mul, mul_comm]
  rfl

end Slab

end Directions
