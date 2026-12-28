module

public import Directions.Margin.Sift28Basic
public import Directions.Reduction.Trace27SharpBridge

/-!
# Upper bounds on arc counts from a general finite direction limit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal
open Trace Slab Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α : ℝ}

theorem code_upper_limit [IsFiniteMeasure Λ] (h : DirectionLimit Q Λ)
    {V : Set ℂ} (hv : IsClosed V) :
    Upper (fun i => fraction ((codes (Q i)).filter fun d => d ∈ V).card
      (Q i).card) (Λ.real V) := by
  intro d hd
  obtain ⟨n,hn⟩ := ((outerTest_limit hv Λ).eventually_lt_const hd).exists
  filter_upwards [(h _ (outerTest_unit hv n).1).eventually_lt_const hn] with i hi
  exact (test_majorant _ hv n).trans_lt hi

theorem label_upper_limit [IsFiniteMeasure Λ] (hg : ∀ i, Regular (Q i))
    (h : DirectionLimit Q Λ) : LabelUpper Q (chartLaw Λ) := by
  intro s w _ d hd
  filter_upwards [code_upper_limit h (closed_arc s w) d ((arc_mass s w).trans_lt hd)] with i hi
  exact (div_le_div_of_nonneg_right (by exact_mod_cast finite_arc (hg i) s w)
    (Nat.cast_nonneg _)).trans_lt hi

end Directions.BandGap.Sift
