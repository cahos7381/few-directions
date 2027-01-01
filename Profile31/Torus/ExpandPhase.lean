/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandRational

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Expand
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

variable {a : ℤ} {w ω η : ℂ} {δ : ℝ}

theorem choose_power (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ 4/(N:ℝ) < δ ∧ 9 ≤ (1+δ)^N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8/δ)
  have hpos : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have h₁ := (div_lt_iff₀ hd).mp hN
  exact ⟨N,Nat.cast_pos.mp hpos,(div_lt_iff₀ hpos).mpr (by linarith),
    le_trans (by linarith) (one_add_mul_le_pow (by linarith) N)⟩

/-- Simultaneously normalize the signed exponent and the unit phase. -/
theorem phase (ha : a ≠ 0) (hw : ‖w‖ = 1) (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1)
    (hn : 0 < n) (hn' : 4/(n:ℝ) < δ) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ ‖x-ω‖ < δ ∧ (x^a/η)^n = w := by
  have hη₀ : η ≠ 0 := fun h => by simp [h] at hη
  let v := w*η^n
  have hv : ‖v‖ = 1 := by unfold v; rw [norm_mul, norm_pow, hw, hη, one_pow, mul_one]
  have hu : ∀ y : ℂ, ‖y‖ = 1 → ∃ x : ℂ, ‖x‖ = 1 ∧ ‖x-ω‖ < δ ∧ x^(a.natAbs*n) = y := by
    intro y hy
    have hp := Int.natAbs_pos.mpr ha
    have hle : (n:ℝ) ≤ ((a.natAbs*n:ℕ):ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left n hp
    obtain ⟨x,hx,h₁,h₂⟩ := root_near y ω _ hy hω (Nat.mul_pos hp hn)
    exact ⟨x,h₁,lt_of_le_of_lt (h₂.trans (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) hle)) hn',hx⟩
  cases a with
  | ofNat a =>
    obtain ⟨x,hx,hb,he⟩ := hu v hv
    refine ⟨x,hx,hb,?_⟩
    change x^(a*n) = v at he
    rw [pow_mul] at he
    change (x^(a:ℤ)/η)^n = w
    rw [div_pow, zpow_natCast,he]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hη₀)
  | negSucc a =>
    obtain ⟨x,hx,hb,he⟩ := hu v⁻¹ (by rw [norm_inv,hv,inv_one])
    refine ⟨x,hx,hb,?_⟩
    rw [Int.natAbs_negSucc, pow_mul] at he
    rw [div_pow, zpow_negSucc, inv_pow, he, inv_inv]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hη₀)

theorem cancel (w : ℂ) (a b : ℤ) (ht : t ≠ 0) :
    (w*t^b)^a / (η*t^a)^b = w^a/η^b := by
  rw [mul_zpow,mul_zpow,←zpow_mul,←zpow_mul,mul_comm b a,
    mul_div_mul_right _ _ (zpow_ne_zero _ ht)]

theorem gain (ha : a ≠ 0) (hη : ‖η‖ = 1) (hd : 0 < δ) (ht : 1+δ ≤ ‖t‖) :
    1+δ ≤ ‖(η*t^a)^a.sign‖ := by
  rw [mul_zpow,←zpow_mul,mul_comm a,Int.sign_mul_self_eq_natAbs,zpow_natCast,
      norm_mul,norm_zpow,hη,one_zpow,one_mul,norm_pow]
  exact ht.trans (le_self_pow₀ (by linarith) (Int.natAbs_pos.mpr ha).ne')

end Expand

end ComplexGap


end Directions.Critical
