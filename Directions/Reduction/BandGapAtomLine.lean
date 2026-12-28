module

public import Directions.Reduction.BandGapAtomMoments

/-!
# All line-supported mass in the normalized limit comes from atoms
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

def atoms (μ : Measure ℂ) := {z | 0 < μ {z}}

theorem countable_atoms (μ : Measure ℂ) [IsProbabilityMeasure μ] : (atoms μ).Countable :=
  Measure.countable_meas_level_set_pos (μ := μ) measurable_id

omit [IsProbabilityMeasure μ] in
theorem atom_live {p : ℂ} (h : p ∈ atoms μ) : p ∈ live μ := by
  intro r hr
  exact lt_of_lt_of_le h (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr)))

theorem line_diffuse_null (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (ho : LocalGraph μ) (p d : ℂ) :
    μ (rayLine p d \ atoms μ) = 0 := by
  let K := (rayLine p d)ᶜ ×ˢ (rayLine p d \ atoms μ)
  have hh := (rayLine_closed p d).measurableSet
  have hk : MeasurableSet K := hh.compl.prod (hh.diff (countable_atoms μ).measurableSet)
  have hs : K ⊆ (rayLine p d)ᶜ ×ˢ rayLine p d := fun _ h => ⟨h.1,h.2.1⟩
  have hg : Observable K :=
    ⟨fun _ h => (line_target p d).1 _ (hs h),
     fun _ h _ h' => (line_target p d).2 _ (hs h) _ (hs h')⟩
  have ht : ∀ e ∈ K, μ {e.2} = 0 := by
    intro e he
    exact nonpos_iff_eq_zero.mp (not_lt.mp he.2.2)
  have he := local_measurable ho hk hg ht
  unfold K at he
  rw [Measure.prod_prod] at he
  exact (mul_eq_zero.mp he).resolve_left (positive_complement hl hp hn p d)

end BandGap

end Directions
