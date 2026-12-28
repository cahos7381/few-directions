module

public import Directions.Rigidity.Trace27GridMesh

/-!
# Stream function for a flow supported on the sublevel edges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}


structure Flow (n : ℕ) (u : Mesh) (t : ℝ) (X Y : Mesh) : Prop where
  x₀ : ∀ j, X 0 j = 0
  y₀ : ∀ i, Y i 0 = 0
  east_edge : ∀ i j, (i,j) ∉ east n u t → X (i+1) j = 0
  north_edge : ∀ i j, (i,j) ∉ north n u t → Y i (j+1) = 0

def stream (X : Mesh) (i j : ℕ) := ∑ k ∈ range j, X i k

def balance (X Y : Mesh) (i j : ℕ) := X (i+1) j - X i j + Y i (j+1) - Y i j

structure Silent (n : ℕ) (u : Mesh) (t : ℝ) (X Y : Mesh) : Prop extends Flow n u t X Y where
  zero : ∀ i j, (i,j) ∈ nodes n u t → balance X Y i j = 0
  low : ∀ i j, (i,j) ∈ faces n u t → stream X (i+1) (j+1) = 0

variable {X Y : Mesh}

theorem Flow.absent (h : Flow n u t X Y) (ha : (i,j) ∉ nodes n u t) :
    X i j = 0 ∧ Y i j = 0 ∧ X (i+1) j = 0 ∧ Y i (j+1) = 0 := by
  rw [nodes_mem] at ha
  refine ⟨?_,?_,h.east_edge _ _ ?_,h.north_edge _ _ ?_⟩
  · cases i with
    | zero => exact h.x₀ j
    | succ k =>
      apply h.east_edge
      rw [east_mem]
      exact fun h' => ha ⟨h'.1,h'.2.1,h'.2.2.2⟩
  · cases j with
    | zero => exact h.y₀ i
    | succ k =>
      apply h.north_edge
      rw [north_mem]
      exact fun h' => ha ⟨h'.1,h'.2.1,h'.2.2.2⟩
  · rw [east_mem]
    exact fun h' => ha ⟨h'.1.le,h'.2.1,h'.2.2.1⟩
  · rw [north_mem]
    exact fun h' => ha ⟨h'.1,h'.2.1.le,h'.2.2.1⟩

theorem Silent.balanced (h : Silent n u t X Y) (i j : ℕ) : balance X Y i j = 0 := by
  by_cases ht : (i,j) ∈ nodes n u t
  · exact h.zero _ _ ht
  obtain ⟨a,b,c,d⟩ := h.absent ht
  simp only [balance,a,b,c,d,sub_zero,add_zero]

theorem stream_up (X : Mesh) (i j : ℕ) :
    stream X i (j+1) = stream X i j + X i j :=
  sum_range_succ _ _

theorem Silent.right (h : Silent n u t X Y) (i j : ℕ) :
    stream X (i+1) j = stream X i j - Y i j := by
  induction j with
  | zero => simp [stream,h.y₀]
  | succ j ih =>
    have hh := h.balanced i j
    unfold balance at hh
    rw [stream_up,stream_up,ih]
    linarith

end Wolff.Lattice

end Directions
