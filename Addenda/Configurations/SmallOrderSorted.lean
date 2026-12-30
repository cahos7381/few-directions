module

public import Addenda.Configurations.SmallOrderLabels

/-!
# Sorted natural indices for candidate grids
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

def indices (n N : ℕ) : Finset (Finset ℕ) :=
  ((range N).powersetCard n).filter (fun A => 0∈A)

def pos (n : ℕ) (A : Finset ℕ) (i : Fin n) : ℕ :=
  if hc : A.card=n then A.orderEmbOfFin hc i else 0

def frac (n N : ℕ) (A : Finset ℕ) (i : Fin n) : ℝ := (pos n A i:ℝ)/N

theorem mem_indices : A∈indices n N ↔ A⊆range N ∧ A.card=n ∧ 0∈A := by
  simp only [indices,mem_filter,mem_powersetCard,and_assoc]

theorem denominator (ha : A∈indices n N) : 0<N :=
  mem_range.mp ((mem_indices.mp ha).1 (mem_indices.mp ha).2.2)

theorem pos_eq (ha : A∈indices n N) :
    pos n A=⇑(A.orderEmbOfFin (mem_indices.mp ha).2.1) := by
  ext i
  simp [pos,(mem_indices.mp ha).2.1]

theorem pos_mem (ha : A∈indices n N) (p : Fin n) : pos n A p∈A := by
  rw [pos_eq ha]
  exact orderEmbOfFin_mem ..

theorem pos_lt (ha : A∈indices n N) (p : Fin n) : pos n A p<N :=
  mem_range.mp ((mem_indices.mp ha).1 (pos_mem ha p))

theorem pos_mono (ha : A∈indices n N) : StrictMono (pos n A) := by
  rw [pos_eq ha]
  exact (A.orderEmbOfFin _).strictMono

theorem pos_surj (ha : A∈indices n N) : Set.range (pos n A)=↑A := by
  rw [pos_eq ha,Finset.range_orderEmbOfFin]

theorem frac_strict (ha : A∈indices n N) : StrictMono (frac n N A) := by
  intro i j h
  unfold frac
  exact div_lt_div_of_pos_right (by exact_mod_cast pos_mono ha h) (by exact_mod_cast denominator ha)

variable [NeZero n]

theorem pos_zero (ha : A∈indices n N) : pos n A 0=0 := by
  obtain ⟨i,hi⟩ := (show 0∈Set.range (pos n A) by rw [pos_surj ha];exact (mem_indices.mp ha).2.2)
  exact Nat.eq_zero_of_le_zero ((pos_mono ha).monotone (Fin.zero_le i) |>.trans hi.le)

theorem frac_normal (ha : A∈indices n N) : AngleGrid.normalized 0 (frac n N A) :=
  ⟨by simp [frac,pos_zero ha],fun i => Residue.angle_mem (pos_lt ha i)⟩

end Turn.SmallOrders

end Directions
