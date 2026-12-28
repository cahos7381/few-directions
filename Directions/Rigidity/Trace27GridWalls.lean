module

public import Directions.Rigidity.Trace27GridCoarea

/-!
# Boundary terms for sums of adjacent grid values
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}
variable {X Y : Mesh}


def box (p q : ℕ) (f : Mesh) : ℝ :=
  ∑ i ∈ range p, ∑ j ∈ range q, f i j

def pairX (f : Mesh) : Mesh := fun i j => f i j + f (i+1) j
def pairY (f : Mesh) : Mesh := fun i j => f i j + f i (j+1)
def wallX (n q : ℕ) (f : Mesh) := ∑ j ∈ range q, (f 0 j + f n j)
def wallY (n p : ℕ) (f : Mesh) := ∑ i ∈ range p, (f i 0 + f i n)

theorem paired (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, (f i + f (i+1))) =
      2 * (∑ i ∈ range (n+1), f i) - (f 0 + f n) := by
  rw [sum_add_distrib]
  linarith only [sum_range_succ f n,sum_range_succ' f n]

theorem acrossY (p n : ℕ) (f : Mesh) :
    box p n (pairY f) = 2*box p (n+1) f - wallY n p f := by
  simp only [box,pairY,wallY,paired, sum_sub_distrib, ← mul_sum]

theorem acrossX (n q : ℕ) (f : Mesh) :
    box n q (pairX f) = 2*box (n+1) q f - wallX n q f := by
  unfold box
  rw [sum_comm,sum_comm (s:=range (n+1)) (t:=range q)]
  unfold wallX
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => paired n (fun i => f i j)

theorem wall_paired (n : ℕ) (f : Mesh)
    (hf : ∀ i j, i ≤ n → j ≤ n → 0 ≤ f i j) :
    wallX n n (pairY f) ≤ 2*wallX n (n+1) f := by
  have hh : wallX n n (pairY f) =
      ∑ j ∈ range n, ((f 0 j + f n j) + (f 0 (j+1) + f n (j+1))) := by
    apply sum_congr rfl
    intro j _
    unfold pairY
    ring
  rw [hh,paired n (fun j => f 0 j + f n j)]
  apply sub_le_self
  have h₀ : 0 ≤ n := Nat.zero_le n
  exact add_nonneg (add_nonneg (hf _ _ h₀ h₀) (hf _ _ le_rfl h₀))
    (add_nonneg (hf _ _ h₀ le_rfl) (hf _ _ le_rfl le_rfl))

theorem corners (n : ℕ) (f : Mesh)
    (hf : ∀ i j, i ≤ n → j ≤ n → 0 ≤ f i j) :
    4*box (n+1) (n+1) f - 2*wallY n (n+1) f - 2*wallX n (n+1) f ≤
    box n n (pairX (pairY f)) := by
  rw [acrossX,acrossY]
  linarith only [wall_paired n f hf]

end Wolff.Lattice

end Directions
