/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryContract
public import Lehmer31.Digits.AlphabetBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Words

/-! Digits in a contracting real scale. The strict upper bound on
the tail makes the representation unique even at the endpoint. -/

variable {q x : ℝ} {d m i j : ℕ}

def width (m : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => (m:ℝ)-1 + q*width m q d

theorem digit_bounds (hp : 0<q) (hc : (m:ℝ)*q≤1)
    (hx : x∈digits m q d) : 0≤x ∧ x≤width m q d ∧ q*x<1 := by
  induction d generalizing x with
  | zero =>
    rw [digits,mem_singleton] at hx
    subst x
    simp [width]
  | succ d ih =>
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    obtain ⟨hl,hv,hh⟩ := ih hy
    have h₁ : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have h₂ := mul_le_mul_of_nonneg_left hv hp.le
    have h₃ := mul_lt_mul_of_pos_left (show (i:ℝ)+q*y<m by linarith) hp
    rw [width]
    exact ⟨by positivity,by linarith,h₃.trans_le (by rw [mul_comm];exact hc)⟩

theorem digits_card (hp : 0<q) (hc : (m:ℝ)*q≤1) (d : ℕ) :
    (digits m q d).card = m^d := by
  induction d with
  | zero => simp [digits]
  | succ d ih =>
    have h (i j : ℕ) (hi : i<j) :
        Disjoint ((digits m q d).image fun x => (i:ℝ)+q*x)
          ((digits m q d).image fun x => (j:ℝ)+q*x) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,he⟩ := mem_image.mp hy
      have hl := (digit_bounds hp hc hu).2.2
      have hr := mul_nonneg hp.le (digit_bounds hp hc hv).1
      have hu' : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
      linarith
    have hg (i : ℕ) (_hi : i∈range m) :
        ((digits m q d).image fun x => (i:ℝ)+q*x).card = m^d :=
      (card_image_of_injective _ (fun _ _ he => mul_left_cancel₀ hp.ne' (add_left_cancel he))).trans ih
    rw [digits,card_biUnion,Finset.sum_congr rfl hg,sum_const,card_range,smul_eq_mul,pow_succ']
    intro i _ j _ hn
    rcases lt_or_gt_of_ne hn with ht|ht
    · exact h i j ht
    exact (h j i ht).symm

end Words

end Boundary

end Directions.Critical
