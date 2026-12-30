module

public import Lift30.Local.LocalExtract
/-!
# Uniform Riemann approximation in one rank coordinate

The grid is indexed by integers and the integral is taken over the
whole real line. Support in an open rank window ensures the exterior
cells vanish. The estimate is uniform in the auxiliary parameters.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

theorem int_interval_sum {f : ℝ → ℝ} (hc : Continuous f) (a : ℤ → ℝ)
    {i j : ℤ} (hij : i ≤ j) :
    (∑ k ∈ Finset.Icc i j, ∫ x in a k..a (k+1), f x) =
      ∫ x in a i..a (j+1), f x := by
  let F k := ∫ x in (0:ℝ)..a k, f x
  have he (m n : ℤ) : (∫ x in a m..a n, f x) = F n-F m := by
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (a m)) (hc.intervalIntegrable _ _))
  simp_rw [he]
  exact int_sum_telescope hij F

theorem grid_interval_sum {f : ℝ → ℝ} (hc : Continuous f)
    {R M : ℕ} (hm : 0 < M) (hs : ∀ x, f x ≠ 0 → |x| < R) :
    (∑ i ∈ intWindow R M, ∫ x in (i:ℝ)/M..((i+1:ℤ):ℝ)/M, f x) =
      ∫ x, f x := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  rw [intWindow,int_interval_sum hc (fun i => (i:ℝ)/M) (by omega)]
  push_cast
  rw [neg_div,mul_div_cancel_right₀ _ hp.ne',add_div,mul_div_cancel_right₀ _ hp.ne',
    intervalIntegral.integral_of_le (by
      have h : 0 ≤ (R:ℝ) := Nat.cast_nonneg _
      have h' : 0 ≤ 1/(M:ℝ) := by positivity
      linarith)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra h
  obtain ⟨hl,hr⟩ := abs_lt.mp (hs x h)
  exact hx ⟨hl,hr.le.trans (le_add_of_nonneg_right (by positivity))⟩

theorem one_cell_error {f : ℝ → ℝ} (hc : Continuous f)
    {M : ℕ} (hm : 0 < M) {ε : ℝ}
    (hmod : ∀ x y : ℝ, dist x y ≤ 1/(M:ℝ) → |f x-f y| ≤ ε) (i : ℤ) :
    |f ((i:ℝ)/M)/M-(∫ x in (i:ℝ)/M..((i+1:ℤ):ℝ)/M, f x)| ≤ ε/M := by
  let a := (i:ℝ)/M
  let b := ((i+1:ℤ):ℝ)/M
  have he : b-a = 1/(M:ℝ) := by
    rw [show b-a = ((i+1:ℤ):ℝ)/M-(i:ℝ)/M from rfl,← sub_div,
      Int.cast_add,Int.cast_one,add_sub_cancel_left]
  have hab : a ≤ b := sub_nonneg.mp (he.ge.trans' (by positivity))
  have hv : f a/M = ∫ _x in a..b, f a := by
    rw [intervalIntegral.integral_const,he,smul_eq_mul,one_div,div_eq_inv_mul]
  change |f a/M-(∫ x in a..b, f x)| ≤ ε/M
  rw [hv,← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),← Real.norm_eq_abs]
  have hh (x : ℝ) (hx : x ∈ uIoc a b) : ‖f a-f x‖ ≤ ε := by
    rw [uIoc_of_le hab,mem_Ioc] at hx
    rw [Real.norm_eq_abs]
    apply hmod
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1.le),← he]
    exact sub_le_sub hx.2 le_rfl
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const hh)
  rw [abs_of_nonneg (sub_nonneg.mpr hab),he]
  exact le_of_eq (by ring)

theorem axisMean_integral_error {f : ℝ → ℝ} (hc : Continuous f)
    {R M : ℕ} (hm : 0 < M) (hs : ∀ x, f x ≠ 0 → |x| < R) {ε : ℝ} (hε : 0 ≤ ε)
    (hmod : ∀ x y : ℝ, dist x y ≤ 1/(M:ℝ) → |f x-f y| ≤ ε) :
    |axisMean R M (fun i => f ((i:ℝ)/M))-(∫ x, f x)| ≤ (2*R+1)*ε := by
  rw [axisMean,← grid_interval_sum hc hm hs,Finset.sum_div,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (fun i _ => one_cell_error hc hm hmod i))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (intWindow_ratio R hm) hε

theorem axisMean_restrict {R M : ℕ} (hm : 0 < M) (hR : R ≤ M)
    {f : ℤ → ℝ} (hs : ∀ i, f i ≠ 0 → |(i:ℝ)/M| < R) :
    axisMean M M f = axisMean R M f := by
  have hsub : intWindow R M ⊆ intWindow M M := by
    intro i hi
    rw [intWindow_mem] at hi ⊢
    exact hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (Nat.cast_nonneg _))
  unfold axisMean
  apply congrArg (fun x : ℝ => x/M)
  symm
  apply Finset.sum_subset hsub
  intro i _ hi
  by_contra h
  exact hi (intWindow_mem.mpr (abs_le_of_normalized hm (hs i h).le))

end Directions.BandGap.Lift
