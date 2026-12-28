module

public import Directions.Occupancy.Roots

/-!
# The convex hull, with an explicit neighbourhood of the centre

For ‖z‖ < 1/2 the numbers (1 + 2 Re(z conj t)) / h give barycentric coordinates
for z with respect to the regular h-gon. This argument also works when we erase
points of the other polygon.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {h : ℕ} {x z : ℂ} {P : Finset ℂ}

theorem sum_pow_roots {k : ℕ} (hk : 0 < k) (hkh : k < h) :
    ∑ t ∈ roots h, t ^ k = 0 := by
  have h0 : 0 < h := lt_trans hk hkh
  obtain ⟨ζ, hζ, hn⟩ : ∃ ζ ∈ roots h, ζ ^ k ≠ 1 := by
    have hp := isPrimitiveRoot_exp h h0.ne'
    exact ⟨_, (mem_roots h0).mpr hp.pow_eq_one, hp.pow_ne_one_of_pos_of_lt hk.ne' hkh⟩
  have hi := mul_right_injective₀ (unit_ne (roots_unit h0 hζ))
  have hperm : (roots h).image (ζ * ·) = roots h := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ hi).ge
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    exact mul_mem_roots h0 hζ ht
  have he : ζ ^ k * (∑ t ∈ roots h, t ^ k) = ∑ t ∈ roots h, t ^ k := by
    calc
      _ = ∑ t ∈ (roots h).image (ζ * ·), t ^ k := by
        rw [sum_image hi.injOn, mul_sum]
        simp only [mul_pow]
      _ = _ := by rw [hperm]
  exact (mul_eq_zero.mp (show (ζ ^ k - 1) * (∑ t ∈ roots h, t ^ k) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem sum_roots (hh : 3 ≤ h) : ∑ t ∈ roots h, t = 0 := by
  simpa only [pow_one] using sum_pow_roots (by decide : 0 < 1) (show 1 < h by omega)

def weight (h : ℕ) (z t : ℂ) : ℝ := (1 + 2 * (z * conj t).re) / h

theorem weight_nonneg (hh : 0 < h) (hz : ‖z‖ < 1 / 2) (hx : x ∈ roots h) :
    0 ≤ weight h z x := by
  have ht := abs_re_le_norm (z * conj x)
  rw [norm_mul, norm_conj, roots_unit hh hx, mul_one] at ht
  exact div_nonneg (by linarith [(abs_le.mp ht).1]) (Nat.cast_nonneg _)

theorem weight_sum (hh : 3 ≤ h) (z : ℂ) : ∑ t ∈ roots h, weight h z t = 1 := by
  have h0 : 0 < h := by omega
  simp only [weight, ← sum_div, sum_add_distrib, ← mul_sum, ← re_sum, sum_const,
    card_roots h0, nsmul_eq_mul, mul_one]
  rw [← map_sum, sum_roots hh]
  simp [h0.ne']

theorem weight_smul (hu : ‖x‖ = 1) (z : ℂ) :
    weight h z x • x = (x + z + conj z * x ^ 2) / h := by
  rw [real_smul, weight, ofReal_div, ofReal_natCast, ofReal_add, ofReal_one, ← add_conj,
    map_mul, conj_conj, div_mul_eq_mul_div]
  congr 1
  linear_combination z * unit_conj hu

theorem weight_barycentre (hh : 3 ≤ h) (z : ℂ) :
    ∑ t ∈ roots h, weight h z t • t = z := by
  have h0 : 0 < h := by omega
  calc
    _ = ∑ t ∈ roots h, (t + z + conj z * t ^ 2) / h :=
      sum_congr rfl fun _ ht => weight_smul (roots_unit h0 ht) _
    _ = _ := by
      rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum,
        sum_pow_roots (by decide : 0 < 2) hh, sum_roots hh, sum_const, card_roots h0,
        nsmul_eq_mul, zero_add, mul_zero, add_zero, mul_div_cancel_left₀ _ (by positivity)]

theorem ball_subset_hull (hh : 3 ≤ h) (hs : roots h ⊆ P) :
    Metric.ball (0 : ℂ) (1 / 2) ⊆ convexHull ℝ (P : Set ℂ) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [← weight_barycentre hh z]
  exact (convex_convexHull ℝ _).sum_mem (fun _ => weight_nonneg (by omega) hz)
    (weight_sum hh z) (fun _ ht => subset_convexHull ℝ _ (hs ht))

theorem centre_interior (hh : 3 ≤ h) (hs : roots h ⊆ P) :
    0 ∈ interior (convexHull ℝ (P : Set ℂ)) :=
  mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨1 / 2, by norm_num, ball_subset_hull hh hs⟩)

theorem extreme_of_unit (hu : ∀ t ∈ P, ‖t‖ ≤ 1) (hx : x ∈ P) (hx1 : ‖x‖ = 1) :
    x ∈ (convexHull ℝ (P : Set ℂ)).extremePoints ℝ := by
  have hsub : convexHull ℝ (P : Set ℂ) ⊆ Metric.closedBall 0 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu t ht
  have he := StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : ℂ) 1
    (show x ∈ Metric.sphere (0 : ℂ) 1 by rwa [Metric.mem_sphere, dist_zero_right])
  exact ⟨subset_convexHull ℝ _ hx, fun _ hy _ hz => he.2 (hsub hy) (hsub hz)⟩

theorem singleInterior_of_roots (hh : 3 ≤ h) (hs : roots h ⊆ P) (hp : 0 ∈ P)
    (hu : ∀ x ∈ P, x ≠ 0 → ‖x‖ = 1) : SingleInterior P 0 := by
  have hi := centre_interior hh hs
  refine ⟨hp, hi, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hn : x ≠ 0 := by
      rintro rfl
      exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hx
    exact mem_erase.mpr ⟨hn, extremePoints_convexHull_subset hx⟩
  · intro x hx
    obtain ⟨hn, hm⟩ := mem_erase.mp hx
    apply extreme_of_unit _ hm (hu _ hm hn)
    intro t ht
    by_cases he : t = 0
    · simp [he]
    exact (hu _ ht he).le

theorem singleInterior_model (hh : 3 ≤ h) : SingleInterior (model h) 0 := by
  refine singleInterior_of_roots hh (fun _ hx => mem_insert_of_mem (mem_union_left _ hx))
    (mem_insert_self ..) ?_
  exact fun _ hx hn => rim_unit (by omega : 0 < h) ((mem_insert.mp hx).resolve_left hn)

end Directions
