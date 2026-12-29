module

public import Directions.Arithmetic.Arithmetic28Abel
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# A Mellin average of the Mangoldt sum

For real s > 1 the kernel (s − 1) t⁻ˢ on (1,∞) has mass one.
The transform of the partial sum is exactly log ζ(s).
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory
open ArithmeticFunction hiding log id
open scoped Topology Classical

namespace Directions.Arithmetic.Mertens

def density (s t : ℝ) : ℝ := (s - 1) * t ^ (-s)

lemma density_nonneg {s t : ℝ} (hs : 1 < s) (ht : 1 < t) : 0 ≤ density s t :=
  mul_nonneg (sub_nonneg.mpr hs.le) (rpow_nonneg (by linarith) _)

lemma density_integrable {s : ℝ} (hs : 1 < s) :
    IntegrableOn (density s) (Set.Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one).const_mul (s-1)

lemma density_tail {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    ∫ t in Set.Ioi a, density s t = a / a ^ s := by
  unfold density
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha,
    show -s + 1 = 1-s by ring, Real.rpow_sub ha, Real.rpow_one]
  have hn : 1 - s ≠ 0 := by linarith
  field_simp
  ring

lemma density_one {s : ℝ} (hs : 1 < s) :
    ∫ t in Set.Ioi 1, density s t = 1 := by
  simp [density_tail hs zero_lt_one]

private def stair (s : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Set.Ici (n:ℝ)).indicator (fun t => atom n * density s t)

private lemma stair_sum (s : ℝ) {t : ℝ} (ht : 1 < t) :
    ∑' n, stair s n t = total t * density s t := by
  have hm (n : ℕ) : n ∈ Icc 0 ⌊t⌋₊ ↔ t ∈ Set.Ici (n : ℝ) := by
    simp [Nat.le_floor_iff (show 0≤t by linarith)]
  rw [tsum_eq_sum (f := fun n => stair s n t) (s := Icc 0 ⌊t⌋₊) (fun n hn =>
    Set.indicator_of_notMem (mt (hm n).mpr hn) _), total, sum_mul]
  exact sum_congr rfl fun n hn => Set.indicator_of_mem ((hm n).mp hn) _

private def term (s : ℝ) (n : ℕ) : ℝ := Λ n / ((n:ℝ) ^ s * log n)

private lemma term_nonneg (s : ℝ) (n : ℕ) : 0 ≤ term s n :=
  div_nonneg vonMangoldt_nonneg
    (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (log_natCast_nonneg _))

private lemma term_summable {s : ℝ} (hs : 1 < s) : Summable (term s) := by
  apply Summable.of_norm_bounded_eventually_nat (Real.summable_one_div_nat_rpow.mpr hs)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hl := log_pos hn'
  have hp : (0:ℝ) < n := by linarith
  rw [norm_of_nonneg (term_nonneg s n), term, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right
    (vonMangoldt_le_log (n := n)) (rpow_nonneg hp.le s)

private lemma stair_integral {s : ℝ} (hs : 1 < s) (n : ℕ) :
    ∫ t in Set.Ioi 1, stair s n t = term s n := by
  unfold stair term
  rw [setIntegral_indicator measurableSet_Ici, integral_const_mul]
  by_cases hn : 1 < n
  · have hp : (1:ℝ) < n := by exact_mod_cast hn
    have hn' : 0 < (n:ℝ) := by linarith
    rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hp), integral_Ici_eq_integral_Ioi,
      density_tail hs hn', atom, weight]
    field_simp
  · interval_cases n <;> simp

/-- The logarithm of the Riemann zeta function is the Mellin average of
the prime-power sum. The equality of the integrals and their finiteness
are supplied together for later subtraction of the main term. -/
theorem total_mellin {s : ℝ} (hs : 1 < s) :
    (∫ t in Set.Ioi 1, total t * density s t) = log (riemannZeta s).re ∧
    IntegrableOn (fun t => total t * density s t) (Set.Ioi 1) := by
  have hi (n : ℕ) : IntegrableOn (stair s n) (Set.Ioi 1) :=
    ((density_integrable hs).const_mul (atom n)).indicator measurableSet_Ici
  have ha : Summable (fun n => ∫ t in Set.Ioi 1, ‖stair s n t‖) := by
    refine (term_summable hs).congr fun n => ?_
    rw [← stair_integral hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    apply (norm_of_nonneg _).symm
    rw [stair, Set.indicator_apply]
    split
    · exact mul_nonneg (atom_nonneg n) (density_nonneg hs ht)
    · exact le_rfl
  have he : (∫ t in Set.Ioi 1, total t * density s t) = ∑' n, term s n := by
    rw [← tsum_congr (stair_integral hs), integral_tsum_of_summable_integral_norm hi ha]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (stair_sum s ht).symm
  refine ⟨by rw [he, log_riemannZeta_eq hs]; rfl, ?_⟩
  have hp : 0 < ∑' n, term s n := by
    apply (term_summable hs).tsum_pos (term_nonneg s) 2
    rw [term, vonMangoldt_apply_prime Nat.prime_two]
    push_cast
    positivity
  by_contra hn
  exact hp.ne' (he.symm.trans (integral_undef hn))

end Directions.Arithmetic.Mertens
