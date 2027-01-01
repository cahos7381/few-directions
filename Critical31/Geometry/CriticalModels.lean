/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalCover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Explicit affine models for bipencils, exponential crosses and three parallel rows. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def Pos (A : Finset ℝ) := ∀ x ∈ A, 0 < x

def powers (q : ℝ) (n : ℕ) := (range n).image (fun i : ℕ => q^i)

def halves (m n : ℕ) : Finset ℝ :=
  (range m).image (fun i : ℕ => (i:ℝ)+1) ∪ (range n).image (fun i : ℕ => (i:ℝ)+1/2)

def arm (A : Finset ℝ) : Finset ℂ := A.image fun x => x • (1:ℂ)

def shaft (B : Finset ℝ) : Finset ℂ := B.image fun y => y • I

def row (r : ℕ) : Finset ℂ := (range r).image fun i : ℕ => spoke (i:ℝ)

def doubled (H : Finset ℂ) : Finset ℂ := insert 0 (H ∪ H.image Neg.neg)

def model (A : Finset ℝ) (H : Finset ℂ) := doubled (arm A ∪ H)

def axesModel (A B : Finset ℝ) := model A (shaft B)

def rowModel (r m n : ℕ) := model (halves m n) (row r)

/-- The two points off the central line can be normalized to ±I. -/
def Bipencil (P : Finset ℂ) : Prop :=
  ∃ (F : PlaneMap) (A : Finset ℝ), A.Nonempty ∧ Pos A ∧ P.image F = axesModel A {1}

/-- Counts on each positive axis, including the initial term 1. -/
def ExponentialCross (P : Finset ℂ) : Prop :=
  ∃ (F : PlaneMap) (q : ℝ) (m n : ℕ), 1 < q ∧ 2 ≤ m ∧ 2 ≤ n ∧
    P.image F = axesModel (powers q m) (powers q n)

/-- Each outer row has r points. Both central chains may be empty. -/
def Tricolumnar (P : Finset ℂ) : Prop :=
  ∃ (F : PlaneMap) (r m n : ℕ), 2 ≤ r ∧ P.image F = rowModel r m n

def LinearFamilies (P : Finset ℂ) := Bipencil P ∨ ExponentialCross P ∨ Tricolumnar P

theorem Pos.halves (m n : ℕ) : Pos (halves m n) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx <;> positivity

theorem Pos.powers (ht : 1 < t) (m : ℕ) : Pos (powers t m) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact pow_pos (zero_lt_one.trans ht) _

theorem halves_card (m n : ℕ) : (halves m n).card = m+n := by
  have hd : Disjoint ((range m).image fun i : ℕ => (i:ℝ)+1)
      ((range n).image fun j : ℕ => (j:ℝ)+1/2) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    have h : 2*j+1 = 2*i+2 := by
      exact_mod_cast (show 2*(j:ℝ)+1 = 2*i+2 by linarith)
    omega
  have hinj (c : ℝ) : Function.Injective (fun i : ℕ => (i:ℝ) + c) :=
    fun _ _ h => Nat.cast_injective (add_right_cancel h)
  unfold halves
  rw [card_union_of_disjoint hd,card_image_of_injective _ (hinj 1),
    card_image_of_injective _ (hinj (1/2)),card_range,card_range]

theorem powers_card (ht : 1 < t) (m : ℕ) : (powers t m).card = m := by
  have h : StrictMono (fun i : ℕ => t ^ i) := fun _ _ h => pow_lt_pow_right₀ ht h
  rw [powers,card_image_of_injective _ h.injective,card_range]

theorem row_card (r : ℕ) : (row r).card = r := by
  have h : Function.Injective (fun i : ℕ => spoke (i:ℝ)) := by
    intro i j he
    exact Nat.cast_injective (congrArg Complex.re he)
  rw [row,card_image_of_injective _ h,card_range]

end Directions.Critical
