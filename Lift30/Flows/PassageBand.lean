/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageMass
public import Lift30.Flows.RowOrbit

/-!
# Weighted frequency between two limiting velocities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {v g : C(K,ℝ)} {a : ℝ}


theorem band_limit {Y : ℤ → K} {x : ℕ → ℤ → ℝ} {P : ℕ → ℤ → Prop} [∀ n, DecidablePred (P n)]
    (hY : RowLaw Y ν) (hx : PositionLaw 2 id x)
    (hv : ∀ y, |v y| ≤ 1) (ha : |a| ≤ 1) (hg : ∀ y, |g y| ≤ 1)
    (hp : ∀ y, 0 ≤ g y)
    (he : ∀ᶠ n in atTop, ∀ i, (0 < tent (x n i) (v (Y i)-a) → P n i) ∧
      (P n i → 0 ≤ tent (x n i) (v (Y i)-a))) :
    Tendsto (fun n => (∑ i ∈ axis (2*n), if P n i then g (Y i) else 0)/(n:ℝ)) atTop
      (𝓝 (∫ y, |v y-a| * g y ∂ν)) := by
  have h₁ : TwoSidedLaw 2 id (fun _ i => Y i) ν := by
    simpa only [zero_add] using hY.moving (N := id) (r := fun _ => 0) (B := 0)
      tendsto_id (Eventually.of_forall fun n => by simp [axis]) 2
  have h₂ (F : C(ℝ × K,ℝ)) :
      Tendsto (fun n => (∑ i ∈ axis (2*n), F (x n i,Y i))/(n:ℝ)) atTop
        (𝓝 (∫ p, F p ∂(windowMeasure.prod ν))) := by
    simpa only [Nat.cast_ofNat,id_eq,windowMeasure] using h₁.product tendsto_id hx F
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨k,hk⟩ := ((low_limit (ν := ν) hv ha hg).eventually_const_lt hr).exists
    filter_upwards [he,(h₂ (low v g a k)).eventually_const_lt hk] with n hn hl
    refine hl.trans_le (div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity))
    exact fun i _ => low_le (hp (Y i)) (hn i).1 k
  intro r hr
  obtain ⟨k,hk⟩ := ((high_limit (ν := ν) hv ha hg).eventually_lt_const hr).exists
  filter_upwards [he,(h₂ (high v g a k)).eventually_lt_const hk] with n hn hl
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)) hl
  exact fun i _ => le_high (hp (Y i)) (hn i).2 k

end Directions.BandGap.Lift.Passage
