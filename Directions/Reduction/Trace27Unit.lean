module

public import Directions.Reduction.Trace27Quantile

/-!
# The signed-cut obstruction in terms of actual open half-lines
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {p n : Measure ℝ} {c : ℝ}

/-- No normalization of the location of the separating point is required.
Only the means of the two half-laws are normalized. -/
theorem half_failure [IsFiniteMeasure p] [IsFiniteMeasure n]
    [NullSingletonClass p] [NullSingletonClass n]
    (hp : ∀ᵐ x ∂p, c < x ∧ x ≤ 3 / 2) (hn : ∀ᵐ x ∂n, x < c ∧ -x ≤ 3 / 2)
    (hpm : mass p = 1 / 2) (hnm : mass n = 1 / 2)
    (hpf : 2 * first p = 1) (hnf : 2 * first n = -1) :
    ∃ a b t : ℝ, c ≤ a ∧ b ≤ c ∧ 0 < t ∧
      t < mass (p.restrict (Ioi a)) + mass (n.restrict (Iio b)) ∧
      Fails (n + p) (p.restrict (Ioi a)) (n.restrict (Iio b)) t := by
  obtain ⟨f, hf, hfi, hfe, hft⟩ := upper_quantile hpm hp
  obtain ⟨g, hg, hgi, hge, hgt⟩ := lower_quantile hnm hn
  have pf : ∀ r, Law (upper f r) f r := portion_law hf.measurable
  have pg : ∀ r, Law (lower g r) (fun u => -g u) r :=
    portion_law (f := fun u => -g u) hg.measurable.neg
  have h1 := law_first (pf 0) zero_le_one
  have h2 := law_first (pg 0) zero_le_one
  rw [hfe, hpf] at h1
  rw [hge, hnf, intervalIntegral.integral_neg] at h2
  have ho : 0 ≤ f 0 + g 0 := by linarith [(hfi 0).1, (hgi 0).1]
  obtain ⟨r, t, hr, ht, ht', fail⟩ :=
    jamison_slice hf hg ho (hfi 1).2 (hgi 1).2 h1.symm (neg_injective h2).symm
  have hr' : r ∈ Icc (0 : ℝ) 1 := by
    rcases hr with h|h
    · rw [h]; exact left_mem_Icc.mpr zero_le_one
    · exact ⟨le_trans (by norm_num) h.1, h.2.le⟩
  refine ⟨f r, -g r, t, (hfi r).1, by linarith [(hgi r).1], ht, ?_, ?_⟩
  · rw [hft _ hr', hgt _ hr', law_mass (pf r) hr'.2, law_mass (pg r) hr'.2]
    linarith
  · rw [hft _ hr', hgt _ hr', ← hfe, ← hge]
    exact fail

end Trace
end Directions
