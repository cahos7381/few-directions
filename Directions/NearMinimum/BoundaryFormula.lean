module

public import Directions.NearMinimum.HalfExceptions

/-!
# Closed formulas for the finite boundary counts

The single-pole contribution has a simple description. At odd
size there is at most one exceptional contribution. At even size
there can also be two inequivalent choices of two near endpoints.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

variable {n k d i j : ℕ}

def firstCase (n k : ℕ) : Prop := k%2 = 0 ∧ ¬(n = 4*k+5 ∧ 3 ∣ n-1)
def secondCase (n k : ℕ) : Prop :=
  n%24 = 11 ∧ 4*k+3 ≤ n ∧ n ≤ 4*k+11

instance (n k : ℕ) : Decidable (firstCase n k) := by unfold firstCase;infer_instance
instance (n k : ℕ) : Decidable (secondCase n k) := by unfold secondCase;infer_instance

theorem odd_indices (hn : 42 ≤ n) (ha : 2*k+4 ≤ n) (ho : Odd n) :
    (d,i,j) ∈ indices n k ↔
    (d = 0 ∧ i = 0 ∧ j = 0 ∧ firstCase n k) ∨
    (d = 2 ∧ i = 0 ∧ j = (n+1)/4-(k+1) ∧ secondCase n k) := by
  rw [eligible_mem,Eligible]
  simp only [order,stride,firstCase,secondCase]
  rw [Nat.odd_iff] at ho
  have hv := sizes (n+d-1) (k+i+j+1)
  omega

set_option maxHeartbeats 260000 in
theorem even_indices (hn : 42 ≤ n) (ha : 2*k+4 ≤ n) (he : Even n) (ho : Odd k) :
    (d,i,j) ∈ indices n k ↔
    (d = 0 ∧ i = 0 ∧ j = 0) ∨
    (d = 1 ∧ i = 0 ∧ j = 0 ∧ ¬(n = 4*k+4 ∧ 3 ∣ n)) ∨
    (d = 3 ∧ i = 0 ∧ j = 0 ∧ n = 4*k+2 ∧ 3 ∣ n+2) ∨
    (d = 3 ∧ ((i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1)) ∧ n = 4*k+10 ∧ 3 ∣ n+2) := by
  rw [eligible_mem,Eligible]
  simp only [order,stride]
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at ho
  obtain ⟨hd,h₁,h₂⟩ := sizes (n+d-1) (k+i+j+1)
  rw [hd]
  generalize h0 : axNum (n+d-1) (k+i+j+1) = a at h₁ ⊢
  generalize h1 : sideNum (n+d-1) (k+i+j+1) = b at h₂ ⊢
  clear hd h0 h1
  constructor
  · intro e
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · by_cases h0 : i+j = 0
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · exfalso
      have hh : d = 2 := by omega
      have hu := h₂.2.1
      clear * - hu hh he
      omega
    exact Or.inl (by omega)
  rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_,_⟩|
    ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩,_,_⟩)
  all_goals omega

end Solo

end Directions
