module

public import Addenda.Configurations.SmallOrderSorted

/-!
# Matching all comparisons by the order of modular sums
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

def addAt (n N : ℕ) (A : Finset ℕ) (i j : Fin n) := (pos n A i+pos n A j)%N

abbrev matchesAt (n N M : ℕ) (A B : Finset ℕ) :=
  ∀ i j k l : Fin n, addAt n N A i j≤addAt n N A k l ↔
    addAt n M B i j≤addAt n M B k l

abbrev distinctAt (n N M : ℕ) (A B : Finset ℕ) :=
  ∃ i : Fin n, M*pos n A i≠N*pos n B i

theorem sums_read (hn : 0<N) (i j : Fin n) :
    sums (frac n N A) i j=(addAt n N A i j:ℝ)/N := by
  rw [sums,frac,frac,←add_div,←Nat.cast_add,Residue.reduce hn]
  rfl

theorem sums_order (hn : 0<N) (i j k l : Fin n) :
    sums (frac n N A) i j≤sums (frac n N A) k l ↔
      addAt n N A i j≤addAt n N A k l := by
  rw [sums_read hn,sums_read hn,div_le_div_iff_of_pos_right (by positivity),Nat.cast_le]

theorem separate (ha : A∈indices n N) (hb : B∈indices n M) :
    distinctAt n N M A B ↔ frac n N A≠frac n M B := by
  have hN := denominator ha
  have hM := denominator hb
  rw [Function.ne_iff]
  apply exists_congr
  intro i
  rw [frac,frac,ne_eq,ne_eq,div_eq_div_iff (by positivity) (by positivity),
    mul_comm (pos n A i:ℝ),mul_comm (pos n B i:ℝ)]
  norm_cast

variable [NeZero n]

theorem signature (ha : A∈indices n N) (hb : B∈indices n M) :
    matchesAt n N M A B ↔ comparisons (frac n N A) (frac n M B) := by
  rw [←ordered.iff_compare (frac_normal ha) (frac_normal hb)]
  unfold matchesAt ordered
  simp only [sums_order (denominator ha),sums_order (denominator hb)]

theorem fraction_grid (ha : A∈indices n N) :
    ∃ u, onGrid 0 (frac n N A) N u ∧ frac n N A=fractions N u := by
  let u (p : Fin n) := (pos n A p:ℤ)
  have he : frac n N A=fractions N u := by ext i; simp [frac,fractions,u]
  exact ⟨u,⟨denominator ha,by simp [u,pos_zero ha],by rw [he];exact fun _ _ _ _ _ _ => Iff.rfl⟩,he⟩

end Turn.SmallOrders

end Directions
