module

public import Addenda.Asymptotics.Escape28Net

/-!
# Exact symmetric-tail inequality for every chord of a quadratic disk density

At squared half-width W the density in depth coordinates is 1 − 2 W t + W t².
The symmetric test uses all points up to depth r and keeps the points up to
depth z as the complementary tails. The three primitives H, A and M give the
mass, first moment and rank-weighted first moment on a single side.
-/

@[expose] public section
noncomputable section

namespace Directions.BandGap.Escape28.Radial

def density (W t : ℝ) := 1 - 2*W*t + W*t^2

def H (W r : ℝ) := r - W*r^2 + W*r^3/3

def A (W r : ℝ) := r - (1+2*W)*r^2/2 + W*r^3 - W*r^4/4

def M (W r : ℝ) := r^2/2 - (1+3*W)*r^3/3 + (13*W+6*W^2)*r^4/12 -
  (4*W+11*W^2)*r^5/15 + W^2*r^6/3 - W^2*r^7/21

def score (W r z : ℝ) :=
  (2*H W 1 + H W r)*(2*A W r) - 4*M W r +
  (2*H W r - 2*H W 1 - 4*H W z)*(2*A W z) + 8*M W z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem net_identity (W r v : ℝ) :
    r * value net (1-W) W (1-r) r (1-v) v =
    1417500 * ((83/50)*(H W r-H W (r*v)) - W*score W r (r*v)) := by
  unfold value net value3 value6 value7 score H A M
  ring

/-- The full two-parameter family of symmetric tail tests, uniform over all
squared half-widths. No floating point estimates enter this theorem. -/
theorem symmetric {W r z : ℝ} (hW : 0 ≤ W) (hW' : W ≤ 1)
    (hz : 0 ≤ z) (hr : z ≤ r) (hr' : r ≤ 1) :
    W*score W r z ≤ (83/50)*(H W r-H W z) := by
  rcases (hz.trans hr).eq_or_lt with h|h
  · rw [← h,show z = 0 by linarith]
    norm_num [score,A,H,M]
  have hv := div_nonneg hz h.le
  have hv' := (div_le_one h).mpr hr
  have hh := mul_nonneg h.le (net_good _ _ _ _ _ _
    (sub_nonneg.mpr hW') hW (sub_nonneg.mpr hr') h.le (sub_nonneg.mpr hv') hv)
  rw [net_identity,mul_div_cancel₀ _ h.ne'] at hh
  linarith

theorem observer {W : ℝ} : 4*W*H W 1 ≤ 3/2 := by
  unfold H
  linarith [sq_nonneg (4*W-3)]

end Directions.BandGap.Escape28.Radial
