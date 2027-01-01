/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.PhysicalPull

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {x y a b c d r : ℝ}

theorem unit_dist (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : |x-y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hx,hy]

theorem reciprocal_move (ha : 1/8 ≤ a) (hb : 1/8 ≤ b)
    (hc : |c| ≤ 2) (hx : a*x = c) (hy : b*y = c) : |x-y| ≤ 128*|a-b| := by
  have hz : 1/64 ≤ a*b := by
    have ha' : 0 ≤ a := by linarith
    linarith only [mul_le_mul_of_nonneg_left hb ha',ha]
  have hh : (a*b)*(x-y)=c*(b-a) := by
    linarith only [congrArg (fun z => b*z) hx,congrArg (fun z => a*z) hy]
  have he := congrArg abs hh
  rw [abs_mul,abs_mul c,abs_of_pos (by linarith : 0<a*b),abs_sub_comm b a] at he
  linarith only [he,mul_le_mul_of_nonneg_right hc (abs_nonneg (a-b)),
    mul_le_mul_of_nonneg_right hz (abs_nonneg (x-y))]

namespace Table

variable {T : Table} {i j k a n l : ℕ} {v w s t H ρ : ℝ}

theorem Pair.pull_lipschitz (h : T.Pair a n l H i j) (hn : T.Normal a n)
    (hv : T.admissible v) (hw : T.admissible w) (ht : 0 ≤ t ∧ t ≤ 1) :
    |T.pull i j v t - T.pull i j w t| ≤ 128*|v-w| := by
  let c := (T.v (T.x i) - T.v (T.x j))*(t-T.f i) -
    (T.v (T.y i)-T.v (T.x j))*(T.f j-T.f i)
  have hu : |c| ≤ 2 := by
    have hx := T.normX _ (T.left i)
    have hy := T.normX _ (T.left j)
    have hz := T.normY _ (T.right i)
    have hh := mul_le_mul (unit_dist ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩)
      (unit_dist ht (hn.band h.fst)) (abs_nonneg _) zero_le_one
    have hh' := mul_le_mul (unit_dist ⟨hz.1,hz.2.le⟩ ⟨hy.1,hy.2.le⟩)
      (unit_dist (hn.band h.snd) (hn.band h.fst)) (abs_nonneg _) zero_le_one
    unfold c
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul]
    linarith only [hh,hh']
  have he : ∀ z, T.admissible z →
      (z-T.v (T.x i))*(T.pull i j z t - t) = c := by
    intro z hz
    unfold c
    linarith only [hz.identity i j t]
  simpa only [sub_sub_sub_cancel_right] using
    reciprocal_move (hv.bounds i).1 (hw.bounds i).1 hu (he v hv) (he w hw)

theorem Pair.near (h : T.Pair a n l H i j) (hn : T.Normal a n)
    (hz : T.zone l i k) (ht : 0 ≤ t ∧ t ≤ 1) :
    |T.pull i j (T.v (T.y k)) t - (t+(T.f i-T.f j))| ≤ 16*discount l := by
  have hv := T.validVelocity k
  let z := T.pull i j (T.v (T.y k)) t - (t+(T.f i-T.f j))
  have he : (T.v (T.y k) - T.v (T.x i))*z =
      (T.v (T.x i) - T.v (T.x j))*(t-T.f j) +
      (T.v (T.y k)-T.v (T.y i))*(T.f j-T.f i) := by
    unfold z
    linarith only [hv.affine i j t]
  have hh : |(T.v (T.y k) - T.v (T.x i))*z| ≤ 2*discount l := by
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,two_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (unit_dist ht (hn.band h.snd))).trans
      h.close) ((mul_le_of_le_one_right (abs_nonneg _)
      (unit_dist (hn.band h.snd) (hn.band h.fst))).trans (zone_close hz))
  rw [abs_mul,abs_of_pos (hv.pos i)] at hh
  change |z| ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_right (hv.bounds i).1 (abs_nonneg z)]

theorem admissible.ramp (hv : T.admissible v) (i j : ℕ) {s t : ℝ} (u : ℝ) :
    ramp (T.pull i j v s) (T.pull i j v t) (T.pull i j v u) = ramp s t u := by
  let r := (v-T.v (T.x j))/(v-T.v (T.x i))
  have hr : 0 < r := div_pos (hv.pos j) (hv.pos i)
  have he : ∀ y, bend (T.pull i j v y) (T.pull i j v u) = r*bend y u := by
    intro y
    rw [bend,bend,hv.factor,mul_max_of_nonneg _ _ hr.le,mul_zero]
  rw [Polar.ramp,he,he,←mul_sub,hv.factor,Polar.ramp]
  exact mul_div_mul_left _ _ hr.ne'

end Table

end Directions.BandGap.Lift.Polar
