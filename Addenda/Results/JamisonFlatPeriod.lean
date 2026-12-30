module

public import Addenda.Angles.AngleFlatOrders

/-!
# Sharp dimension-sensitive bounds for cyclic addition tables
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open AngleGrid AngleRay AngleSieve AngleFlat Turn.Frequency
variable {ι : Type} [Fintype ι] {a : ι} {f : ι → ℝ} {x : Fin (n+1) → ℝ}

/-- Only the integral equalities obstruct divisibility. -/
theorem jamison_equality_index : period a f∣N ↔ ∃ z,tied a f N z :=
  index_iff

theorem jamison_period_dimension (hx : AngleGrid.normalized 0 x) :
    (0<degrees x ↔ mobile 0 x) ∧ period 0 x * 2^degrees x≤2^n :=
  ⟨degrees_iff hx,period_degrees hx.1⟩

/-- Fixing the origin leaves n coordinates. Every dimension attains the period bound. -/
theorem jamison_period_sharp (hr : r≤n) :
    ∃ x : Fin (n+1) → ℝ,AngleGrid.normalized 0 x ∧ Function.Injective x ∧
      degrees x=n-r ∧ period 0 x=2^r :=
  AngleFlat.sharp hr

theorem jamison_period_half (hf : AngleGrid.normalized a f) (hm : mobile a f) :
    2*period a f≤tinyCost (Fintype.card ι) ∧
    (∀ N,AngleFlat.ready (Fintype.card ι) N → (N∈AngleSieve.spectrum a f ↔ period a f∣N)) :=
  ⟨half_period hf hm,fun _ => after_ready hf hm⟩

theorem jamison_tighter_orders {R : Finset ℂ → Prop} (hr : stable R) (hn : 5≤n) :
    (∀ d∈basic n (orders n R),2*d≤2^(n-1)) ∧
    cycleSize n (orders n R)∣(Icc 1 (2^(n-2))).lcm id ∧
    (∀ N≥AngleFlat.threshold n,N∈orders n R ↔ ∃ d∈basic n (orders n R),d∣N) :=
  ⟨fun _ => half_basic hr hn,half_cycle hr hn,fun _ => new_tail hr hn⟩

end Directions
