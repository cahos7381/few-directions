module

public import Directions.Reduction.SlabFailure

/-!
# No normalized one-dimensional probability law can pass all the signed energy tests
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Slab
variable {f g : ℝ → ℝ}

/-- A normalized pair of increasing quantile functions has an explicit type of
violating cut. The two candidate measures are the upper and lower tails, each
of mass (1-r)/2. The strict inequality in Fails holds for *every* submeasure
of their sum of mass t. The functions need not be continuous or strictly increasing. -/
theorem jamison_slice (hf : Monotone f) (hg : Monotone g)
    (ho : 0 ≤ f 0 + g 0) (he : f 1 ≤ 3 / 2) (he' : g 1 ≤ 3 / 2)
    (hn : (∫ u in (0 : ℝ)..1, f u) = 1) (hn' : (∫ u in (0 : ℝ)..1, g u) = 1) :
    ∃ r t : ℝ, (r = 0 ∨ r ∈ Set.Ico (1 / 2 : ℝ) 1) ∧ 0 < t ∧ t < 1 - r ∧
      Fails (slice f g) (upper f r) (lower g r) t := by
  obtain ⟨r, hr, h⟩ := concrete_failure hf hg ho he he' hn hn'
  obtain ⟨t, ht, ht', hw⟩ := violation h
  have hr' : r ≤ 1 := hr.elim (fun h => by rw [h]; norm_num) (fun h => h.2.le)
  have p : Law (upper f r) f r := portion_law hf.measurable _
  have n : Law (lower g r) (fun u => -g u) r :=
    portion_law (f := fun u => -g u) hg.measurable.neg _
  rw [law_mass p hr', law_mass n hr'] at ht'
  exact ⟨r, t, hr, ht, by linarith, hw⟩

/-- A gap of 1/5120 between the two integral bounds. -/
theorem jamison_slice_gap (hf : MonotoneOn f (Set.Icc 0 1)) (hz : 0 ≤ f (1 / 5))
    (havg : (∫ u : ℝ in 0..1, f u) = 1)
    (hcap : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, f u ≤ cap u) :
    (∫ u : ℝ in 0..1, |u - 7 / 20| * f u) ≤ (1 - 7 / 20) / 2 - 1 / 5120 :=
  quantile_gap hf hz havg hcap

/-- If a two-sided selection works at all masses, the tail endpoints obey an
explicit rational bound, even when the selected masses on the two sides differ. -/
theorem jamison_slice_endpoints {a b m : ℝ} (ha : a ≤ 3 / 2) (hb : b ≤ 3 / 2)
    (hm : 0 < m) (ht : TwoTails a b m) :
    (a + b) / 2 ≤ 1 / 2 + 1 / (1 + 3 / 4 * m) :=
  tail_bound ha hb hm ht

end Directions
