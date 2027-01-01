/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryExpand
public import Odd31.Boundary.BoundaryRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! A large collection of almost affine symmetries forces a linear
boundary error, unless the parameters are collinear or the only
multipliers are the two real units. -/

variable {A : Finset ℝ} {S : Finset ℂ} {r j : ℕ}

def rounds (r : ℕ) := 12 + 2*Nat.clog 2 r
def C (r : ℕ) := 2 * cost (rounds r) * r

theorem rounds_large (hr : 1 ≤ r) : 12*cost (rounds r)*r + 3 < 3^(rounds r) := by
  have he (i : ℕ) : 124 * 2^(12+2*i) * 2^i ≤ 3^(12+2*i) := by
    induction i with
    | zero => decide
    | succ i hi =>
      rw [Nat.mul_succ,←Nat.add_assoc,pow_add (2:ℕ) (12+2*i) 2,
        pow_add (3:ℕ) (12+2*i) 2,pow_succ (2:ℕ) i]
      calc
        _ = 124 * 2^(12+2*i) * 2^i * 8 := by ring
        _ ≤ _ := Nat.mul_le_mul hi (by decide : 8 ≤ 3^2)
  have h₁ : 124 * 2^rounds r * r ≤ 3^rounds r :=
    (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1<2) r)).trans (he _)
  have h₂ : 0 < 2^rounds r * r := Nat.mul_pos (Nat.two_pow_pos _) hr
  have h₃ : cost (rounds r)*r ≤ 10*2^rounds r*r :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  nlinarith

theorem bound_at (hn : ∀ z∈S,z.re≠0)
    (hb : ∀ z∈S,Near A r (fun x => z.re*x+z.im))
    (hnc : ¬Collinear ℝ (S : Set ℂ))
    (hs : ∃ z∈S, z.re≠1 ∧ z.re≠-1)
    (hj : (12*cost j*r+3) < 3^j*S.card) :
    A.card ≤ 2*cost j*r := by
  obtain ⟨B,hB,hc⟩ := seed hn hb hnc
  obtain ⟨z,hz,h₁,h₂⟩ := hs
  obtain ⟨W,hW,hg⟩ := expand (hn z hz) h₁ h₂ (hb z hz) hB j
  by_contra! hk
  have hu := moves_bound hW (by rwa [←mul_assoc])
  have hm : 3^j*S.card ≤ 3*(W.card-1) := calc
    _ ≤ 3^j*(3*(B.card-1)) := Nat.mul_le_mul_left _ hc
    _ = 3*(3^j*(B.card-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hg
  rw [mul_assoc 12] at hj
  omega

/-- The error per affine map can be any fixed multiple of the
number of parameters. The conclusion is linear in that number. -/
theorem linear_slack (hr : 1 ≤ r) (_h₀ : 1∈S) (hn : ∀ z∈S,z.re≠0)
    (hb : ∀ z∈S,Near A (r*S.card) (fun x => z.re*x+z.im))
    (hnc : ¬Collinear ℝ (S : Set ℂ)) (hs : ∃ z∈S, z.re≠1 ∧ z.re≠-1) :
    A.card ≤ C r*S.card := by
  unfold C
  rw [mul_assoc _ r]
  apply bound_at hn hb hnc hs
  have hm := Nat.mul_lt_mul_of_pos_right (rounds_large hr)
    (show 0<S.card by have := three_points hnc;omega)
  rw [Nat.add_mul,mul_assoc _ r] at hm
  have := three_points hnc
  omega

theorem C_one : C 1 = 81912 := by decide +kernel

theorem linear (h₀ : 1∈S) (hn : ∀ z∈S,z.re≠0)
    (hb : ∀ z∈S,Near A S.card (fun x => z.re*x+z.im))
    (hnc : ¬Collinear ℝ (S : Set ℂ)) (hs : ∃ z∈S, z.re≠1 ∧ z.re≠-1) :
    A.card ≤ 81912*S.card := by
  rw [←C_one]
  exact linear_slack le_rfl h₀ hn (by rw [one_mul];exact hb) hnc hs

end Boundary

end Directions.Critical
