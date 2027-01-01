/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDRealLabels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Real variable parameters and ordinary real Cartesian slopes.
The asymptotic limits are uniform in the multiplier and the increments. -/

open IntermediateField Real RealModel

namespace Reals

variable {d k : ℕ} {q : ℝ} {v : Fin d → ℝ}

theorem escape_estimate (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hs : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) (mark : Bool) :
    estimate d k (minimum (fun A => (missed A q v).card) k mark) 16 18 := by
  rw [minimum,escape_prices]
  exact SharpD.escape_estimate hd hk hl ha (real_transcendental hs) (lift_independent hv) mark

theorem joint_estimate (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hs : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) (mark : Bool) :
    estimate d k (minimum (fun A => joint A q v) k mark) 16 28 := by
  rw [minimum,joint_prices]
  exact SharpD.joint_estimate hd hk hl ha (real_transcendental hs) (lift_independent hv) mark

theorem direction_estimate (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hs : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) (mark : Bool) :
    estimate d k (Cartesian.leastExcess (template q v) k mark) 16 28 := by
  rw [least_eq]
  exact SharpD.direction_estimate hd hk hl ha (real_transcendental hs) (lift_independent hv) mark

variable {r : ℕ → ℝ} {w : ℕ → Fin d → ℝ}
  (hd : 1≤d)
  (h : ∀ᶠ k : ℕ in atTop, Transcendental ℚ (r k) ∧ LinearIndependent ℚ⟮r k⟯ (w k))
  (mark : ℕ → Bool)

include hd h

theorem escape_limit :
    Tendsto (fun k : ℕ => (minimum (fun A => (missed A (r k) (w k)).card) k (mark k):ℝ)*
      log k/k-main d (log (log k))) atTop (nhds 0) := by
  apply estimate.limit (a:=16) (b:=18)
  filter_upwards [large d,h] with k hk hh
  exact escape_estimate hd hk.1 hk.2.1 hk.2.2 hh.1 hh.2 (mark k)

theorem joint_limit :
    Tendsto (fun k : ℕ => (minimum (fun A => joint A (r k) (w k)) k (mark k):ℝ)*
      log k/k-main d (log (log k))) atTop (nhds 0) := by
  apply estimate.limit (a:=16) (b:=28)
  filter_upwards [large d,h] with k hk hh
  exact joint_estimate hd hk.1 hk.2.1 hk.2.2 hh.1 hh.2 (mark k)

theorem direction_limit :
    Tendsto (fun k : ℕ => (Cartesian.leastExcess (template (r k) (w k)) k (mark k):ℝ)*
      log k/k-main d (log (log k))) atTop (nhds 0) := by
  apply estimate.limit (a:=16) (b:=28)
  filter_upwards [large d,h] with k hk hh
  exact direction_estimate hd hk.1 hk.2.1 hk.2.2 hh.1 hh.2 (mark k)

end Reals

end Directions.Critical.ComplexGap.SharpD
