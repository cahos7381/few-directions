module

public import Directions.Rigidity.Trace27GridExterior

/-!
# Zero flow when all retained faces and vertices have zero output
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


theorem Silent.high_corners (h : Silent n u t X Y) (rise : rising n u)
    (hi : i ≤ n) (hj : j ≤ n) (ht : t < u i j) :
    stream X i j = 0 ∧ stream X (i+1) j = 0 ∧
    stream X i (j+1) = 0 ∧ stream X (i+1) (j+1) = 0 := by
  obtain ⟨a,b,c⟩ := h.around (i:=i) (j:=j) (by simp [nodes_mem,ht.not_ge])
  have h₀ := h.high rise hi hj ht
  exact ⟨h₀,a.trans h₀,b.trans h₀,c.trans h₀⟩

theorem Silent.all_zero (h : Silent n u t X Y) (rise : rising n u)
    (hi : i ≤ n) (hj : j ≤ n) : stream X i j = 0 := by
  cases i with
  | zero => exact h.left _
  | succ i =>
    cases j with
    | zero => simp [stream]
    | succ j =>
      by_cases h₁ : t < u i j
      · exact (h.high_corners rise (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj) h₁).2.2.2
      by_cases h₂ : t < u (i+1) j
      · exact (h.high_corners rise hi (Nat.le_of_succ_le hj) h₂).2.2.1
      by_cases h₃ : t < u i (j+1)
      · exact (h.high_corners rise (Nat.le_of_succ_le hi) hj h₃).2.1
      by_cases h₄ : t < u (i+1) (j+1)
      · exact h.high rise hi hj h₄
      exact h.low i j (faces_mem.mpr ⟨hi,hj,⟨le_of_not_gt h₁,le_of_not_gt h₂⟩,
        le_of_not_gt h₃,le_of_not_gt h₄⟩)

theorem Silent.frame (h : Silent n u t X Y) (rise : rising n u)
    (hi : i ≤ n+1) (hj : j ≤ n+1) : stream X i j = 0 := by
  rcases hi.eq_or_lt with h₁|h₁
  · subst i
    exact h.last _
  rcases hj.eq_or_lt with h₂|h₂
  · subst j
    exact h.top _
  exact h.all_zero rise (Nat.le_of_lt_succ h₁) (Nat.le_of_lt_succ h₂)

theorem Silent.horizontal (h : Silent n u t X Y) (rise : rising n u)
    (he : (i,j) ∈ east n u t) : X (i+1) j = 0 := by
  obtain ⟨hi,hj,_⟩ := east_mem.mp he
  have hh := stream_up X (i+1) j
  rw [h.frame rise (by omega) (by omega),h.all_zero rise hi hj,zero_add] at hh
  exact hh.symm

theorem Silent.vertical (h : Silent n u t X Y) (rise : rising n u)
    (he : (i,j) ∈ north n u t) : Y i (j+1) = 0 := by
  obtain ⟨hi,hj,_⟩ := north_mem.mp he
  have hh := h.right i (j+1)
  rw [h.frame rise (by omega) (by omega),h.all_zero rise hi hj] at hh
  linarith

end Wolff.Lattice

end Directions
