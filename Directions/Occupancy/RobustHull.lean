module

public import Directions.Occupancy.Boundary

/-!
# Stability of the central disk under arbitrary deletions

For any unit axis, the projections of the 2h vertices have sum 0 and sum
of squares h. If all remaining projections are at most r, sum (x+1)(x-r)
over the full set. This gives an explicit inradius lower bound after t < h/2
deletions, without requiring an entire regular polygon to survive.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {h : ℕ} {P : Finset ℂ} {z : ℂ}

theorem rim_sum (hh : 3 ≤ h) (ho : Odd h) : ∑ t ∈ rim h, t = 0 := by
  have h0 := ho.pos
  rw [rim, sum_union (roots_disjoint_layer h0 I_ne_zero (rot_ne_one ho)), layer,
    sum_image (mul_right_injective₀ I_ne_zero).injOn, ← mul_sum, sum_roots hh, mul_zero, add_zero]

theorem rim_sq_projection (ho : Odd h) (hz : ‖z‖ = 1) :
    ∑ t ∈ rim h, (z * t).re ^ 2 = (h : ℝ) := by
  have h0 := ho.pos
  rw [rim, sum_union (roots_disjoint_layer h0 I_ne_zero (rot_ne_one ho)), layer,
    sum_image (mul_right_injective₀ I_ne_zero).injOn, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ roots h, (1 : ℝ) := by
      refine sum_congr rfl fun t ht => ?_
      rw [mul_comm I, ← mul_assoc, mul_I_re, neg_sq, sq, sq, ← normSq_apply,
        normSq_eq_norm_sq, norm_mul, hz, roots_unit h0 ht, one_mul, one_pow]
    _ = _ := by simp [card_roots h0]

theorem projection_le (hz : ‖z‖ = 1) (x : ℂ) : |(z * x).re| ≤ ‖x‖ := by
  simpa only [norm_mul, hz, one_mul] using abs_re_le_norm (z * x)

def diskRadius (h t : ℕ) : ℝ := ((h : ℝ) - 2 * t) / (2 * (h - (t : ℝ)))

theorem diskRadius_pos {t : ℕ} (ht : 2 * t < h) : 0 < diskRadius h t := by
  have ha : 2 * (t : ℝ) < h := by exact_mod_cast ht
  have hb : (t : ℝ) < h := by exact_mod_cast (show t < h by omega)
  exact div_pos (sub_pos.mpr ha) (mul_pos (by norm_num) (sub_pos.mpr hb))

/-- No unit projection of the retained vertices can be bounded by a smaller number. -/
theorem support_lower (hh : 3 ≤ h) (ho : Odd h) (hz : ‖z‖ = 1)
    (ht : 2 * (rim h \ P).card < h) {r : ℝ}
    (hp : ∀ t ∈ P, (z * t).re ≤ r) : diskRadius h (rim h \ P).card ≤ r := by
  let T := rim h \ P
  have h0 := ho.pos
  have htr : (T.card : ℝ) < h := by exact_mod_cast (show T.card < h by unfold T; omega)
  have hr : diskRadius h T.card ≤ 1 := by
    rw [diskRadius, div_le_iff₀ (by linarith : 0 < 2 * (h - (T.card : ℝ)))]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  by_cases hlarge : 1 ≤ r
  · exact hr.trans hlarge
  let f (t : ℂ) := (z * t).re ^ 2 + (1 - r) * (z * t).re - r
  have hsum : ∑ t ∈ rim h, f t = (h : ℝ) - (2 * h) * r := by
    simp only [f, sum_sub_distrib, sum_add_distrib, ← mul_sum, rim_sq_projection ho hz,
      ← re_sum, sum_const, nsmul_eq_mul,
      card_rim h0 ho, Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_sum, rim_sum hh ho, mul_zero, zero_re, mul_zero, add_zero]
  have hremain : ∑ t ∈ rim h \ T, f t ≤ 0 := by
    apply sum_nonpos
    intro t ht
    have hm := (mem_sdiff.mp ht).1
    have hmem : t ∈ P := by
      by_contra hn
      exact (mem_sdiff.mp ht).2 (mem_sdiff.mpr ⟨hm, hn⟩)
    have ha := projection_le hz t
    rw [rim_unit h0 hm] at ha
    have hb := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (z * t).re + 1 by
      linarith [(abs_le.mp ha).1]) (sub_nonpos.mpr (hp t hmem))
    unfold f
    linarith
  have hmissing : ∑ t ∈ T, f t ≤ T.card * (2 * (1 - r)) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro t ht
    have ha := projection_le hz t
    rw [rim_unit h0 (mem_sdiff.mp ht).1] at ha
    have hx := abs_le.mp ha
    have hb := mul_nonneg (show 0 ≤ 1 - (z * t).re by linarith [hx.2])
      (show 0 ≤ (z * t).re + 2 - r by linarith [hx.1])
    unfold f
    linarith
  have hdecomp := sum_sdiff (f := f) (show T ⊆ rim h from sdiff_subset)
  change diskRadius h T.card ≤ r
  rw [diskRadius, div_le_iff₀ (by linarith : 0 < 2 * (h - (T.card : ℝ)))]
  linarith

/-- A quantitative disk inside the hull, for deletions from either polygon. -/
theorem disk_subset_hull (hh : 3 ≤ h) (ho : Odd h) (hp : 0 ∈ P)
    (ht : 2 * (rim h \ P).card < h) :
    Metric.ball (0 : ℂ) (diskRadius h (rim h \ P).card) ⊆ convexHull ℝ (P : Set ℂ) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  by_contra hn
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((P.finite_toSet.isCompact_convexHull ℝ).isClosed) hn
  let q : ℂ := ⟨f 1, -f I⟩
  have hq (t : ℂ) : (q * t).re = f t := by
    have h1 : t.re • (1 : ℂ) + t.im • I = t := by
      simp only [real_smul, mul_one, re_add_im]
    have he := congrArg f h1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
    simp only [q, mul_re]
    linarith
  have hpos : 0 < ‖q‖ := by
    apply norm_pos_iff.mpr
    intro h
    have ha := (hf _ (subset_convexHull ℝ _ hp)).trans hu
    rw [map_zero, ← hq x, h, zero_mul, zero_re] at ha
    exact lt_irrefl _ ha
  let z := ‖q‖⁻¹ • q
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  have he (t : ℂ) : (z * t).re = ‖q‖⁻¹ * f t := by
    rw [show z = ‖q‖⁻¹ • q from rfl, smul_mul_assoc, smul_re, smul_eq_mul, hq]
  have ha := (abs_le.mp (projection_le hz x)).2
  apply (not_le_of_gt hx)
  apply support_lower hh ho hz ht
  intro t hm
  apply le_trans _ ha
  rw [he, he]
  exact mul_le_mul_of_nonneg_left ((hf _ (subset_convexHull ℝ _ hm)).trans hu).le
    (inv_nonneg.mpr hpos.le)

theorem singleInterior_after_deletions (hh : 3 ≤ h) (ho : Odd h) (hp : 0 ∈ P)
    (hs : P ⊆ model h) (ht : 2 * (rim h \ P).card < h) : SingleInterior P 0 := by
  have hi : 0 ∈ interior (convexHull ℝ (P : Set ℂ)) :=
    mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨_, diskRadius_pos ht, disk_subset_hull hh ho hp ht⟩)
  refine ⟨hp, hi, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hn : x ≠ 0 := by
      rintro rfl
      exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hx
    exact mem_erase.mpr ⟨hn, extremePoints_convexHull_subset hx⟩
  · intro x hx
    obtain ⟨hn, hm⟩ := mem_erase.mp hx
    exact extreme_of_unit (fun y hy => (mem_insert.mp (hs hy)).elim (by rintro rfl; simp)
      (fun he => (rim_unit ho.pos he).le)) hm (rim_unit ho.pos ((mem_insert.mp (hs hm)).resolve_left hn))

end Directions
