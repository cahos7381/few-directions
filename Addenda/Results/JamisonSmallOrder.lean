module

public import Addenda.Configurations.SmallOrderCorrect

/-!
# A small-grid test for the complete eventual order law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.SmallOrders Turn.Frequency

theorem jamison_small_table_test (hn : 5≤n) :
    SmallOrders.unbounded n m k=true ↔ {N | Realized n m k N}.Infinite :=
  scan_unbounded hn

theorem jamison_small_table_steps (hn : 5≤n) :
    basicSteps n m k=basic n {N | Realized n m k N} ∧
    (∀ N≥AngleSieve.primitiveBound n,Realized n m k N ↔ ∃ d∈basicSteps n m k,d∣N) := by
  refine ⟨basic_scan hn,?_⟩
  rw [basic_scan hn,←check_basic hn]
  exact fun _ => check_profile hn

theorem jamison_small_table_period (hn : 5≤n) :
    0<smallCycle n m k ∧ (∀ h,recurs {N | Realized n m k N} h ↔ smallCycle n m k∣h) := by
  rw [small_cycle_eq hn]
  exact ⟨check_period_pos hn,fun _ => check_cycle hn⟩

theorem jamison_small_table_uniform (hn : 5≤n) :
    (SmallOrders.unbounded n m k=true ↔ (freeCatalog n (gapData m 0 k)).Nonempty) ∧
    (SmallOrders.unbounded n m k=true → fullSize n (gapData m 0 k)) ∧
    (SmallOrders.unbounded n m k=false → (catalog n (gapData m 0 k)).Finite) := by
  rw [scan_equiv hn]
  exact jamison_vacancy_escape hn

end Directions
