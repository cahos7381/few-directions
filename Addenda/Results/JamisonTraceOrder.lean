module

public import Addenda.Limits.TraceOrderLaw

/-!
# Eventual periods for sweeps, vacancy data and direction counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Frequency

/-- A condition closed under labelled copies has an effectively periodic exact-order set. -/
theorem jamison_stable_orders {R : Finset ℂ → Prop} (hr : stable R) (hn : 5≤n) :
    law n (orders n R) ∧ ((orders n R).Infinite ↔ (catalog n R).Infinite) ∧
    ((orders n R).Infinite ↔ (freeCatalog n R).Nonempty) ∧
    ((orders n R).Infinite → fullSize n R) :=
  ⟨orders_law hr hn,(infinite_orders hr hn).trans (infinite_catalog hr hn).symm,
    (infinite_orders hr hn).trans (has_free hr hn).symm,
    fun h => ((infinite_orders hr hn).mp h).size hr hn⟩

theorem jamison_sweep_orders (hn : 5≤P.card) :
    law P.card (sweeping P) ∧ ((sweeping P).Infinite ↔ (Ranging.realizations P).Infinite) := by
  refine ⟨?_,sweep_infinite hn⟩
  rw [←sweep_orders]
  exact orders_law (sweep_stable _) hn

theorem jamison_direction_orders (hn : 5≤n) :
    law n (plain n m) ∧ ((plain n m).Infinite ↔ (Moduli.classes n m).Infinite) := by
  refine ⟨?_,plain_infinite hn⟩
  rw [←plain_orders]
  exact orders_law (directions_stable _) hn

theorem jamison_vacancy_orders (hn : 5≤n) : law n {N | Realized n m k N} := by
  rw [←data_orders]
  exact orders_law (gap_stable ..) hn

theorem jamison_check_infinite (hn : 5≤n) :
    checkInfinite n m k=true ↔ {N | Realized n m k N}.Infinite :=
  check_infinite hn

theorem jamison_vacancy_escape (hn : 5≤n) :
    (checkInfinite n m k=true ↔ (freeCatalog n (gapData m 0 k)).Nonempty) ∧
    (checkInfinite n m k=true → fullSize n (gapData m 0 k)) ∧
    (checkInfinite n m k=false → (catalog n (gapData m 0 k)).Finite) :=
  ⟨data_size hn,data_many hn,data_finite hn⟩

theorem jamison_check_period (hn : 5≤n) :
    0<checkCycle n m k ∧ (∀ h,recurs {N | Realized n m k N} h ↔ checkCycle n m k∣h) ∧
    (∀ N≥AngleSieve.primitiveBound n,Realized n m k N ↔ ∃ d∈checkBasic n m k,d∣N) :=
  ⟨check_period_pos hn,fun _ => check_cycle hn,fun _ => check_profile hn⟩

end Directions
