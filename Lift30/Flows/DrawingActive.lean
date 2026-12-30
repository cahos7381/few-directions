/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingTriangle
public import Lift30.Ranks.RankFlowRows

/-!
# Selecting a nonzero stationary component with pairwise distinct slopes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average Paths
namespace Drawing

open Projection
variable {B : ℝ}

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}


theorem Weak.three_mass (e : Weak h φ ν) :
    (ν : Measure (State B)) {x | (system B).Three x} ≠ 0 := by
  obtain ⟨L,ht⟩ := e.triangles_mass
  intro h0
  have he : (ν : Measure (State B)) (triangles L) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0,
      e.stationary.separated e.basic.2.1] with x hn hs hx
    obtain ⟨z,_,hz⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨l,_,hl⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨r,_,hr⟩ := Set.mem_iUnion₂.mp hl
    exact hn ⟨0,1,z,hs _ _ _ hr.1,hs _ _ _ hr.2.1,hs _ _ _ hr.2.2⟩
  rw [measureReal_def,he,ENNReal.toReal_zero] at ht
  exact lt_irrefl _ ht

def activeLaw (ν : ProbabilityMeasure (State B)) :=
  (ν : Measure (State B)).restrict {x | (system B).Three x}

theorem Weak.active_nonzero (e : Weak h φ ν) : NeZero (activeLaw ν) :=
  ⟨fun hh => e.three_mass (Measure.restrict_eq_zero.mp hh)⟩

theorem Weak.active (e : Weak h φ ν) :
    (system B).Marked (activeLaw ν) horiz clockData ∧
      (system B).Stationary (activeLaw ν) ∧
      (∀ᵐ x ∂activeLaw ν, (system B).Single x) ∧
      (∀ᵐ x ∂activeLaw ν, (system B).FinitePlots x ⌊B⌋₊) ∧
      ∀ᵐ x ∂activeLaw ν, Injective ((system B).speed x) := by
  obtain ⟨hm,hs,hf⟩ := e.basic
  have hi : ∀ᵐ x ∂activeLaw ν, Injective ((system B).speed x) := by
    filter_upwards [ae_restrict_mem e.stationary.measurable_three,
      ae_restrict_of_ae (e.stationary.distinct hs hf)] with x hx hi
    exact hi hx
  exact ⟨⟨hm.marks,hm.ratios,fun t k => ae_restrict_of_ae (hm.shift t k),
    ae_restrict_of_ae hm.drawing⟩,e.stationary.restrict_three,ae_restrict_of_ae hs,
    ae_restrict_of_ae hf,hi⟩

end Drawing

end Directions.BandGap.Lift.Rank

