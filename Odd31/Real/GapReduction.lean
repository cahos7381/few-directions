/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Weights.MassGrowth
public import Odd31.BoundaryDirection

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Many external points yield many simultaneous translations.
The number of distinct sums then tests the excess in directions. -/

namespace Boundary

variable {P : Finset ℂ} {x y : ℂ} {k r e : ℕ}

theorem word_obstruction (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x≠y)
    (hk : (sectionLine P x y).card=k) (hr : P.card-k=r)
    (he : (lines P).card≤k+e+1) (h : ¬Pattern P x y) :
    3 ≤ r ∧ r ≤ 3*e ∧ ∃ q : ℝ, 1<q ∧
      ∀ d : ℕ, 10*e*d < k → (Words.words q d).card * r ≤ 6*k+2*r := by
  obtain ⟨A,S,D,h₀,ha,hs,hd⟩ := alternatives hp hx hy hn h
  rw [hk] at ha hs
  rw [hr] at hs
  have h₁ := three_points h₀.noncol
  have h₂ := jamison_ungar hp
  have h₃ : D.card ≤ A.card + e := by omega
  obtain ⟨B,hB,hb⟩ := triple_seed h₀.cover h₃ h₀.regular h₀.noncol
  obtain ⟨q,hq,hc⟩ := scales h₀.cover h₃ h₀.unit h₀.regular h₀.scale
  refine ⟨by omega,by omega,q,hq,fun d hk' => ?_⟩
  have ht : 2*(d*(3*e+2*e)) < A.card := by rw [ha];convert hk' using 1;ring
  have hu := Words.word_bound hq hc hB ht
  have hrb : r ≤ 3*(B.card-1) := hs ▸ hb
  let w := (Words.words q d).card
  calc
    _ ≤ (w-1+1)*r := Nat.mul_le_mul_right r (by omega)
    _ = r*(w-1)+r := by ring
    _ ≤ 3*(B.card-1)*(w-1)+r := Nat.add_le_add_right (Nat.mul_le_mul_right _ hrb) _
    _ = 3*((B.card-1)*(w-1))+r := by ring
    _ ≤ 3*(4*(d*(3*e+2*e))+1)+r := Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
    _ ≤ 6*k+2*r := by omega

theorem choose_length (hk : 0<k) (he : 0<e) :
    ∃ d : ℕ, 10*e*d < k ∧ k ≤ 10*e*(d+1) := by
  refine ⟨(k-1)/(10*e),?_,?_⟩
  · have := Nat.mul_div_le (k-1) (10*e)
    omega
  · have := Nat.lt_mul_div_succ (k-1) (by omega : 0<10*e)
    omega

end Boundary

end Directions.Critical
