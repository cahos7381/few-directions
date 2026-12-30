module

public import Lift30.Flows.AnchorPools

/-! # Quantitative separation in the six anchor boxes

The ordinate is a perturbation of a strictly convex quadratic graph.
All constants are explicit. Both a target lying on the diagonal and one
near the horizontal center of the boxes have the same time window.
-/

@[expose] public section

noncomputable section
namespace Lift30

def anchorArc (h v : ℝ) : ℝ := v - (v-h)/4 + (v-h)^2/64

def arcSlope (h v w : ℝ) : ℝ := 3/4 + (v+w-2*h)/64

def NearArc (h g v y : ℝ) : Prop :=
  |v| ≤ 1 ∧ |y-anchorArc h v| ≤ g^2/1024

def InteriorTime (g t : ℝ) : Prop := g/32 < t ∧ t < 1-g/32

structure ArcScale (h g : ℝ) : Prop where
  center : |h| ≤ 1
  pos : 0 < g
  small : g ≤ 1

variable {h g v w z x y r s a b d n : ℝ}

theorem arc_diff (h v w : ℝ) :
    anchorArc h v - anchorArc h w = arcSlope h v w * (v-w) := by
  unfold anchorArc arcSlope
  ring

theorem arc_bounds (hh : |h| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    11/16 ≤ arcSlope h v w ∧ arcSlope h v w ≤ 13/16 := by
  rw [abs_le] at hh hv hw
  unfold arcSlope
  constructor <;> linarith

theorem arc_lipschitz (hh : |h| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |anchorArc h v - anchorArc h w| ≤ |v-w| := by
  obtain ⟨hl,hr⟩ := arc_bounds hh hv hw
  rw [arc_diff,abs_mul,abs_of_nonneg (by linarith : 0 ≤ arcSlope h v w)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem nearArc_of_box (hh : |h| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hx : |v-w| ≤ g^2/4096) (hy : |y-anchorArc h w| ≤ g^2/4096) :
    NearArc h g v y := by
  refine ⟨hv,?_⟩
  have ht := abs_sub_le y (anchorArc h w) (anchorArc h v)
  have ha := arc_lipschitz hh hw hv
  rw [abs_sub_comm w v] at ha
  linarith only [ht,ha,hx,hy,sq_nonneg g]

theorem arc_slope_error (hg : 0 < g) (hx : NearArc h g v x)
    (hy : NearArc h g w y) (hd : g ≤ |v-w|) :
    |(x-y)/(v-w)-arcSlope h v w| ≤ g/512 := by
  have hp := hg.trans_le hd
  have he : (x-y)/(v-w)-arcSlope h v w =
      ((x-anchorArc h v)-(y-anchorArc h w))/(v-w) := by
    rw [div_sub' (abs_pos.mp hp)]
    congr 1
    linarith only [arc_diff h v w]
  rw [he,abs_div]
  apply (div_le_iff₀ hp).mpr
  have hl := mul_le_mul_of_nonneg_left hd hg.le
  linarith only [abs_sub (x-anchorArc h v) (y-anchorArc h w),hx.2,hy.2,hl]

theorem arc_slope_gap (hg : 0 < g)
    (hx : NearArc h g v x) (hy : NearArc h g w y) (hr : NearArc h g z r)
    (hvw : g ≤ |v-w|) (hvz : g ≤ |v-z|) (hwz : g ≤ |w-z|) :
    g/128 < |(x-y)/(v-w) - (x-r)/(v-z)| := by
  have h₁ := arc_slope_error hg hx hy hvw
  have h₂ := arc_slope_error hg hx hr hvz
  have h₃ := abs_sub_le (arcSlope h v w) ((x-y)/(v-w)) (arcSlope h v z)
  have h₄ := abs_sub_le ((x-y)/(v-w)) ((x-r)/(v-z)) (arcSlope h v z)
  have he : arcSlope h v w - arcSlope h v z = (w-z)/64 := by unfold arcSlope; ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 64),
    abs_sub_comm (arcSlope h v w)] at h₃
  linarith only [h₁,h₂,h₃,h₄,hwz,hg]

namespace ArcScale

variable (H : ArcScale h g)
include H

theorem square : g^2 ≤ g := by nlinarith only [H.pos,H.small]

theorem mutual_time (hx : NearArc h g v x) (hy : NearArc h g w y)
    (hd : g ≤ |v-w|) : InteriorTime g ((x-y)/(v-w)) := by
  have he := abs_le.mp (arc_slope_error H.pos hx hy hd)
  have hb := arc_bounds H.center hx.1 hy.1
  constructor <;> linarith only [H.small,he,hb]

theorem upper (hx : NearArc h g v x) (hv : h+g ≤ v) :
    h+g/8 < x ∧ x < v-g/8 := by
  obtain ⟨hl,hr⟩ := arc_bounds H.center hx.1 H.center
  have he := arc_diff h v h
  rw [show anchorArc h h = h by unfold anchorArc; ring] at he
  have hn : 0 ≤ v-h := by linarith only [hv,H.pos]
  have h₁ := mul_le_mul_of_nonneg_right hl hn
  have h₂ := mul_le_mul_of_nonneg_right hr hn
  have herr := abs_le.mp hx.2
  constructor <;> linarith only [h₁,h₂,he,herr,hv,H.square,H.pos]

theorem lower (hx : NearArc h g v x) (hv : v ≤ h-g) :
    v+g/8 < x ∧ x < h-g/8 := by
  obtain ⟨hl,hr⟩ := arc_bounds H.center H.center hx.1
  have he := arc_diff h h v
  rw [show anchorArc h h = h by unfold anchorArc; ring] at he
  have hn : 0 ≤ h-v := by linarith only [hv,H.pos]
  have h₁ := mul_le_mul_of_nonneg_right hl hn
  have h₂ := mul_le_mul_of_nonneg_right hr hn
  have herr := abs_le.mp hx.2
  constructor <;> linarith only [h₁,h₂,he,herr,hv,H.square,H.pos]

omit H in
private theorem interior_of_gap (hg : 0 < g) (hd : d ≤ 2)
    (hl : g/16 < n) (hr : n < d-g/16) : InteriorTime g (n/d) := by
  have hp : 0 < d := by linarith
  have he := mul_le_mul_of_nonneg_left hd hg.le
  constructor
  · apply (lt_div_iff₀ hp).mpr; linarith
  · apply (div_lt_iff₀ hp).mpr; linarith

/-- The target is either on the diagonal (the shortening step) or
within g/16 of the height h (the step covering arbitrary particles). -/
theorem opposite_upper (hx : NearArc h g v x) (hv : h+g ≤ v)
    (hs : |s| ≤ 1) (hside : s ≤ h) (ht : r = s ∨ |r-h| ≤ g/16) :
    s ≠ v ∧ InteriorTime g ((r-x)/(s-v)) := by
  have hd : v-s ≤ 2 := by linarith only [(abs_le.mp hx.1).2,(abs_le.mp hs).1]
  obtain ⟨hl,hr⟩ := H.upper hx hv
  refine ⟨by linarith only [hside,hv,H.pos],?_⟩
  rw [← neg_sub x r, ← neg_sub v s, neg_div_neg_eq]
  apply interior_of_gap H.pos hd
  · rcases ht with rfl | ht
    · linarith only [hl,hside,H.pos]
    · linarith only [hl,abs_le.mp ht]
  · rcases ht with rfl | ht
    · linarith only [hr,H.pos]
    · linarith only [hr,hside,abs_le.mp ht]

theorem opposite_lower (hx : NearArc h g v x) (hv : v ≤ h-g)
    (hs : |s| ≤ 1) (hside : h ≤ s) (ht : r = s ∨ |r-h| ≤ g/16) :
    s ≠ v ∧ InteriorTime g ((r-x)/(s-v)) := by
  have hd : s-v ≤ 2 := by linarith only [(abs_le.mp hs).2,(abs_le.mp hx.1).1]
  obtain ⟨hl,hr⟩ := H.lower hx hv
  refine ⟨by linarith only [hside,hv,H.pos],?_⟩
  apply interior_of_gap H.pos hd
  · rcases ht with rfl | ht
    · linarith only [hr,hside,H.pos]
    · linarith only [hr,abs_le.mp ht]
  · rcases ht with rfl | ht
    · linarith only [hl,H.pos]
    · linarith only [hl,hside,abs_le.mp ht]

end ArcScale

theorem InteriorTime.smaller {t r : ℝ} (ht : t ≠ 0)
    (hg : 0 < g) (hr : InteriorTime g r) : |t*r| < |t| := by
  rw [abs_mul,abs_of_pos (by linarith only [hr.1,hg] : 0 < r)]
  exact mul_lt_of_lt_one_right (abs_pos.mpr ht) (by linarith only [hr.2,hg])

end Lift30
