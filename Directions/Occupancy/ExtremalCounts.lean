module

public import Directions.Occupancy.DivisorFormula

/-!
# Closed counts for the minimizers in the four residue classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {h n t a : ℕ}

theorem contribution_zero (h : ℕ) :
    cyclicContribution h 0 + reflectionContribution h 0 = 2 * h := by
  simp [cyclicContribution, reflectionContribution, Nat.sum_totient, two_mul]

theorem contribution_one (h : ℕ) :
    cyclicContribution h 1 + reflectionContribution h 1 = 2 * h := by
  simp [cyclicContribution, reflectionContribution]

theorem contribution_two (ho : Odd h) :
    cyclicContribution h 2 + reflectionContribution h 2 = (2 * h).choose 2 + h * h := by
  have hg : h.gcd 2 = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right h 2) with he | he
    · exact he
    · have ha := Nat.gcd_dvd_left h 2
      rw [he] at ha
      obtain ⟨_, rfl⟩ := ho
      omega
  simp [cyclicContribution, hg, reflectionContribution]

theorem contribution_three (h : ℕ) :
    cyclicContribution h 3 + reflectionContribution h 3 =
      (2 * h).choose 3 + if 3 ∣ h then 2 * (2 * h / 3) else 0 := by
  by_cases hd : 3 ∣ h
  · have hg := Nat.gcd_eq_right hd
    simp [cyclicContribution, hg, Nat.prime_three.divisors, Nat.totient_prime Nat.prime_three,
      reflectionContribution, hd]
  · have hg := ((Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right h 3)).resolve_right
      (fun he => hd (he ▸ Nat.gcd_dvd_left h 3))
    simp [cyclicContribution, hg, reflectionContribution, hd]

theorem count_two_simplify (h0 : 0 < h) (he : a * (2 * h) = (2 * h).choose 2 + h * h) :
    a = (3 * h - 1) / 2 := by
  have ha : (2 * h).choose 2 * 2 = (2 * h) * (2 * h - 1) := by
    simpa using Nat.choose_succ_right_eq (2 * h) 1
  have hb : 2 * a + 1 = 3 * h := by
    apply Nat.mul_right_cancel (show 0 < 2 * h by omega)
    have hc : 2 * h - 1 + 1 = 2 * h := by omega
    nlinarith [congrArg (fun z : ℕ => 2 * h * z) hc]
  omega

theorem count_three_simplify (h0 : 0 < h)
    (he : a * (2 * h) = (2 * h).choose 3 + if 3 ∣ h then 2 * (2 * h / 3) else 0) :
    a = ((2 * h - 1) * (h - 1) + if 3 ∣ h then 2 else 0) / 3 := by
  have ha : (2 * h).choose 2 * 2 = (2 * h) * (2 * h - 1) := by
    simpa using Nat.choose_succ_right_eq (2 * h) 1
  have hb : (2 * h).choose 3 * 3 = ((2 * h - 1) * (h - 1)) * (2 * h) := by
    calc
      _ = (2 * h).choose 2 * (2 * h - 2) := Nat.choose_succ_right_eq _ 2
      _ = ((2 * h).choose 2 * 2) * (h - 1) := by
        rw [show 2 * h - 2 = 2 * (h - 1) by omega, mul_assoc]
      _ = _ := by rw [ha]; ring
  have hc : (if 3 ∣ h then 2 * (2 * h / 3) else 0) * 3 =
      (if 3 ∣ h then 2 else 0) * (2 * h) := by
    split_ifs with hd
    · rw [mul_assoc, Nat.div_mul_cancel (dvd_mul_of_dvd_right hd 2)]
    · simp
  have hd : a * 3 = (2 * h - 1) * (h - 1) + if 3 ∣ h then 2 else 0 := by
    apply Nat.mul_right_cancel (show 0 < 2 * h by omega)
    rw [mul_right_comm, he, add_mul, hb, hc, add_mul]
  omega

/-- Number of real affine classes of minimizers. -/
def minimizerCount (n : ℕ) : ℕ :=
  (shapes n (6 * (n / 4) + 3)).ncard

theorem minimizer_count_identity (hn : threshold ≤ n) (ht : t + n = 2 * orderFor n + 1) :
    minimizerCount n * (2 * orderFor n) =
      cyclicContribution (orderFor n) t + reflectionContribution (orderFor n) t := by
  have := threshold_ge
  rw [minimizerCount, show 6 * (n / 4) + 3 = 3 * orderFor n by unfold orderFor; omega]
  exact (count_shapes_divisors hn (orderFor_odd n) (by unfold orderFor; omega) ht).2

/-- One affine class if n ≡ 3 or 2, otherwise the explicit two- or three-deletion count. -/
theorem minimizer_count (hn : threshold ≤ n) :
    let h := orderFor n
    (n % 4 = 3 → minimizerCount n = 1) ∧
    (n % 4 = 2 → minimizerCount n = 1) ∧
    (n % 4 = 1 → minimizerCount n = (3 * h - 1) / 2) ∧
    (n % 4 = 0 → minimizerCount n = ((2 * h - 1) * (h - 1) +
      if 3 ∣ h then 2 else 0) / 3) := by
  have ho := orderFor_odd n
  have h0 := ho.pos
  have h1 : 0 < 2 * orderFor n := by omega
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · have he := minimizer_count_identity (t := 0) hn (by unfold orderFor; omega)
    apply Nat.mul_right_cancel h1
    rw [he, contribution_zero, one_mul]
  · have he := minimizer_count_identity (t := 1) hn (by unfold orderFor; omega)
    apply Nat.mul_right_cancel h1
    rw [he, contribution_one, one_mul]
  · have he := minimizer_count_identity (t := 2) hn (by unfold orderFor; omega)
    rw [contribution_two ho] at he
    exact count_two_simplify h0 he
  · have he := minimizer_count_identity (t := 3) hn (by unfold orderFor; omega)
    rw [contribution_three] at he
    exact count_three_simplify h0 he

end Directions
