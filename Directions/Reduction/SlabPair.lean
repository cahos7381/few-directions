module

public import Directions.Reduction.SlabLaw

/-!
# The energy of an equal pair of quantile tails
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

def average (f g : ℝ → ℝ) (u : ℝ) : ℝ := (f u + g u) / 2

theorem average_mono (hf : Monotone f) (hg : Monotone g) : Monotone (average f g) :=
  fun _ _ h => div_le_div_of_nonneg_right (add_le_add (hf h) (hg h)) (by norm_num)

theorem average_integral (hf : Monotone f) (hg : Monotone g) (t : ℝ) :
    (∫ u in t..1, average f g u) = ((∫ u in t..1, f u) + (∫ u in t..1, g u)) / 2 := by
  unfold average
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable]

theorem weighted_average (hf : Monotone f) (hg : Monotone g) (t : ℝ) (h : ℝ → ℝ)
    (hh : Continuous h) :
    (∫ u in t..1, h u * average f g u) =
    ((∫ u in t..1, h u * f u) + (∫ u in t..1, h u * g u)) / 2 := by
  unfold average
  simp_rw [← mul_div_assoc, mul_add]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hf.intervalIntegrable.continuousOn_mul hh.continuousOn)
      (hg.intervalIntegrable.continuousOn_mul hh.continuousOn)]

theorem difference_first (hf : Monotone f) (hg : Monotone g) (ht : t ≤ 1)
    (hl : Law μ f t) (hr : Law ν (fun u => -g u) t) :
    first μ - first ν = ∫ u in t..1, average f g u := by
  have hn := law_first hr ht
  rw [intervalIntegral.integral_neg] at hn
  rw [average_integral hf hg, ← law_first hl ht]
  linarith

theorem pair_same [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Monotone f) (hg : Monotone g) (ht : t ≤ 1)
    (hl : Law μ f t) (hr : Law ν (fun u => -g u) t) (hμ : Bounded μ) (hν : Bounded ν) :
    energy μ μ + energy ν ν = ∫ u in t..1, (2 * u - 1 - t) * average f g u := by
  rw [weighted_average hf hg t (fun u => 2 * u - 1 - t) (by fun_prop),
    ← law_positive hμ hl hf ht, ← law_negative hν hr hg ht]
  ring

theorem pair_diff [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Monotone f) (hg : Monotone g) (ht : t ≤ 1)
    (hl : Law μ f t) (hr : Law ν (fun u => -g u) t) (hμ : Bounded μ) (hν : Bounded ν)
    (hp : Within μ a (3 / 2)) (hn : Within ν (-3 / 2) b) (hab : b ≤ a) :
    energy μ ν + energy ν μ = (1 - t) * ∫ u in t..1, average f g u := by
  rw [forward hp hn hab hμ hν, backward hp hn hab hμ hν,
    ← difference_first hf hg ht hl hr, law_mass hl ht, law_mass hr ht]
  ring

theorem pair_energy [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Monotone f) (hg : Monotone g) (ht : t ≤ 1)
    (hl : Law μ f t) (hr : Law ν (fun u => -g u) t) (hμ : Bounded μ) (hν : Bounded ν)
    (hp : Within μ a (3 / 2)) (hn : Within ν (-3 / 2) b) (hab : b ≤ a) :
    energy (μ + ν) (μ + ν) = 2 * ∫ u in t..1, (u - t) * average f g u := by
  rw [energy_add_first hμ hν (bounded_sum hμ hν), energy_add_second hμ hμ hν,
    energy_add_second hν hμ hν]
  have hj := pair_same hf hg ht hl hr hμ hν
  have hk := pair_diff hf hg ht hl hr hμ hν hp hn hab
  have hi : IntervalIntegrable (average f g) volume t 1 :=
    (average_mono hf hg).intervalIntegrable
  have hh : (∫ u in t..1, (2 * u - 1 - t) * average f g u) +
      (1 - t) * (∫ u in t..1, average f g u) =
      2 * ∫ u in t..1, (u - t) * average f g u := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (hi.continuousOn_mul (g := fun u => 2 * u - 1 - t) (by fun_prop))
        (hi.const_mul (1 - t))]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  linarith only [hj, hk, hh]

end Slab

end Directions
