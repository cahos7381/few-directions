module

public import Directions.Reduction.SlabPair

/-!
# A fixed-mass test implies the integral lower bound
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

/-- The quantile laws of the entire two sides, separated at a common median. -/
def Sides (γ : Measure ℝ) (f g : ℝ → ℝ) (μ ν : Measure ℝ) : Prop :=
  γ = μ + ν ∧ Law μ f 0 ∧ Law ν (fun u => -g u) 0 ∧
  ∃ c : ℝ, Within μ c (3 / 2) ∧ Within ν (-3 / 2) c

/-- The tails of ranks in (t,1] straddle the remainder. -/
def Trim (γ : Measure ℝ) (f g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ μ ν α : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ IsFiniteMeasure α ∧
    γ = ν + μ + α ∧ Law μ f t ∧ Law ν (fun u => -g u) t ∧
    ∃ a b : ℝ, b ≤ a ∧ Within μ a (3 / 2) ∧ Within ν (-3 / 2) b ∧ Within α b a

/-- The full-slice variational bound for a selected mass t, in terms of the remainder. -/
def Cut (γ μ ν : Measure ℝ) (t : ℝ) : Prop :=
  ∃ α : Measure ℝ, IsFiniteMeasure α ∧ α ≤ γ ∧ mass α = 1 - t ∧
    energy γ γ - energy α α ≤ 3 / 2 * t + (energy μ μ + energy ν ν) / 2

theorem trimmed [IsFiniteMeasure α] (hf : Monotone f) (hg : Monotone g)
    (ht : t ≤ 1) (hγ : Bounded γ) (h : Trim γ f g t)
    (hle : α ≤ γ) (hm : mass α = 1 - t) :
    energy α α ≤ 2 * ∫ u in t..1, (u - t) * average f g u := by
  obtain ⟨p, n, r, ip, inn, ir, rfl, hp, hn, a, b, hab, hp', hn', hr⟩ := h
  obtain ⟨bn, bp⟩ := within_sum.mp (within_sum.mp hγ).1
  have eq : mass n = mass p := (law_mass hn ht).trans (law_mass hp ht).symm
  have eq' : mass α = mass (n + p) := by
    rw [mass_add, hm, law_mass hn ht, law_mass hp ht]
    ring
  have q := optimal hn' hp' hr eq hle eq' hγ
  rw [add_comm n p, pair_energy hf hg ht hp hn bp bn hp' hn' hab] at q
  exact q

theorem whole [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hf : Monotone f) (hg : Monotone g)
    (hγ : Bounded γ) (h : Sides γ f g μ ν)
    (havg : (∫ u in (0 : ℝ)..1, average f g u) = 1) :
    energy γ γ = 2 * (∫ u in (0 : ℝ)..1, u * average f g u) ∧
    energy μ μ + energy ν ν = energy γ γ - 1 := by
  obtain ⟨rfl, hp, hn, c, hp', hn'⟩ := h
  obtain ⟨bp, bn⟩ := within_sum.mp hγ
  refine ⟨?_, ?_⟩
  · simpa using pair_energy hf hg zero_le_one hp hn bp bn hp' hn' le_rfl
  · have q := pair_diff hf hg zero_le_one hp hn bp bn hp' hn' le_rfl
    rw [havg] at q
    rw [energy_add_first bp bn (bounded_sum bp bn), energy_add_second bp bp bn,
      energy_add_second bn bp bn]
    linarith only [q]

theorem folded (hf : Monotone f) (havg : (∫ u in (0 : ℝ)..1, f u) = 1)
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (∫ u in (0 : ℝ)..1, |u - t| * f u) =
    2 * (∫ u in t..1, (u - t) * f u) - (∫ u in (0 : ℝ)..1, u * f u) + t := by
  have hi (a b : ℝ) : IntervalIntegrable (fun u => (u - t) * f u) volume a b :=
    hf.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hj (a b : ℝ) : IntervalIntegrable (fun u => |u - t| * f u) volume a b :=
    hf.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hd : (∫ u in (0 : ℝ)..1, (u - t) * f u) = (∫ u in (0 : ℝ)..1, u * f u) - t := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub
      (hf.intervalIntegrable.continuousOn_mul (g := fun u => u) (by fun_prop))
      (hf.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul, havg, mul_one]
  have hl : (∫ u in (0 : ℝ)..t, |u - t| * f u) = -(∫ u in (0 : ℝ)..t, (u - t) * f u) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le h₀]
    intro u hu
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_mul]
  have hr : (∫ u in t..1, |u - t| * f u) = (∫ u in t..1, (u - t) * f u) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le h₁]
    intro u hu
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hj 0 t) (hj t 1), hl, hr]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t 1), hd]

theorem cut_lower [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Monotone f) (hg : Monotone g) (hγ : Bounded γ)
    (havg : (∫ u in (0 : ℝ)..1, average f g u) = 1)
    (h : Sides γ f g μ ν) (h₀ : 0 ≤ t) (h₁ : t ≤ 1)
    (ht : Trim γ f g t) (hc : Cut γ μ ν t) :
    (1 - t) / 2 ≤ ∫ u in (0 : ℝ)..1, |u - t| * average f g u := by
  obtain ⟨α, hα, hx, hm, hh⟩ := hc
  have hl := trimmed hf hg h₁ hγ ht hx hm
  obtain ⟨hu, hv⟩ := whole hf hg hγ h havg
  rw [folded (average_mono hf hg) havg h₀ h₁]
  linarith only [hu, hv, hl, hh]

end Slab

end Directions
