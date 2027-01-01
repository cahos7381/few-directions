/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexReal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A E : Finset V} {v : Fin d → V}

variable [DecidableEq V] {w : Fin (d+1) → V} {a : V}

/-- The zero step and the independent generators. -/
def moves (v : Fin d → V) : Finset V := insert 0 (univ.image v)

/-- The complete discrete simplex of radius `n`, including its faces. -/
def solid (v : Fin d → V) (n : ℕ) : Finset V := n • moves v

omit [Module ℚ V] in
@[simp] theorem mem_moves : a ∈ moves v ↔ a = 0 ∨ ∃ i, v i = a := by
  simp [moves]

omit [Module ℚ V] in
theorem submoves (w : Fin (d+1) → V) : moves (w ∘ Fin.succ) ⊆ moves w := by
  intro a ha
  rcases mem_moves.mp ha with h | ⟨i, h⟩
  · exact mem_moves.mpr (Or.inl h)
  · exact mem_moves.mpr (Or.inr ⟨i.succ, h⟩)

omit [Module ℚ V] in
theorem moves_eq (w : Fin (d+1) → V) : moves w = {w 0} ∪ moves (w ∘ Fin.succ) := by
  apply Subset.antisymm
  · intro a ha
    rcases mem_moves.mp ha with h | ⟨i, rfl⟩
    · exact mem_union_right _ (mem_moves.mpr (Or.inl h))
    cases i using Fin.cases with
    | zero => exact mem_union_left _ (mem_singleton_self _)
    | succ j => exact mem_union_right _ (mem_moves.mpr (Or.inr ⟨j, rfl⟩))
  · exact union_subset (singleton_subset_iff.mpr (mem_moves.mpr (Or.inr ⟨0, rfl⟩))) (submoves w)

omit [Module ℚ V] in
@[simp] theorem solid_zero (v : Fin d → V) : solid v 0 = 0 := by simp [solid]

omit [Module ℚ V] in
theorem solid_succ (v : Fin d → V) (n : ℕ) : solid v (n+1) = solid v n + moves v := by
  simp only [solid, succ_nsmul]

omit [Module ℚ V] in
theorem solid_split (w : Fin (d+1) → V) (n : ℕ) :
    solid w (n+1) = solid (w ∘ Fin.succ) (n+1) ∪ (solid w n + {w 0}) := by
  induction n with
  | zero =>
    rw [solid_succ, solid_succ, solid_zero, solid_zero, zero_add, zero_add, zero_add,
      union_comm, moves_eq w]
  | succ n ih =>
    apply Subset.antisymm
    · rw [solid_succ w (n+1), moves_eq w, add_union]
      apply union_subset (subset_union_right ..)
      conv_lhs => rw [ih, union_add, ← solid_succ]
      apply union_subset (subset_union_left ..)
      apply Subset.trans _ (subset_union_right ..)
      rw [add_right_comm]
      exact add_subset_add (by rw [solid_succ]; exact add_subset_add (Subset.refl _) (submoves w))
        (Subset.refl _)
    · apply union_subset (nsmul_subset_nsmul_left (submoves w))
      rw [succ_nsmul]
      exact add_subset_add (Subset.refl _) (singleton_subset_iff.mpr
        (mem_moves.mpr (Or.inr ⟨0, rfl⟩)))

theorem solid_linear_nonneg (f : V →ₗ[ℚ] ℚ) (hf : ∀ i, 0 ≤ f (v i))
    (ha : a ∈ solid v n) : 0 ≤ f a := by
  induction n generalizing a with
  | zero =>
    rw [solid_zero, Finset.mem_zero] at ha
    simp [ha]
  | succ n ih =>
    rw [solid_succ] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp ha
    rw [map_add]
    apply add_nonneg (ih hx)
    rcases mem_moves.mp hy with rfl | ⟨i, rfl⟩
    · simp
    · exact hf i

theorem solid_linear_eq_zero (f : V →ₗ[ℚ] ℚ) (hf : ∀ i, f (v i) = 0)
    (ha : a ∈ solid v n) : f a = 0 := by
  have h := solid_linear_nonneg (-f) (fun i => by simp [hf]) ha
  exact le_antisymm (by simpa using h) (solid_linear_nonneg f (fun i => (hf i).ge) ha)

theorem solid_disjoint (hw : LinearIndependent ℚ w) (n : ℕ) :
    Disjoint (solid (w ∘ Fin.succ) (n+1)) (solid w n + {w 0}) := by
  obtain ⟨f, h₀, hi⟩ := height hw
  refine disjoint_left.mpr fun a ha h' => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp h'
  have he := solid_linear_eq_zero f (v := w ∘ Fin.succ) hi ha
  have hx' := solid_linear_nonneg f (v := w) (by
    intro i
    cases i using Fin.cases with
    | zero => simp [h₀]
    | succ j => simp [hi]) hx
  rw [mem_singleton.mp hy, map_add, h₀] at he
  linarith

theorem card_solid (hv : LinearIndependent ℚ v) (n : ℕ) :
    (solid v n).card = (n+d).choose d := by
  induction d generalizing n with
  | zero =>
    have h : moves v = 0 := by
      ext a
      simp only [Finset.mem_zero, mem_moves]
      simp
    simp [solid, h]
  | succ d ih =>
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [solid_split, card_union_of_disjoint (solid_disjoint hv _),
        ih (hv.comp _ (Fin.succ_injective d)), card_add_singleton, ihn,
        show n + 1 + d = n + (d + 1) by omega,
        show n + 1 + (d + 1) = n + (d + 1) + 1 by omega,
        Nat.choose_succ_succ']

theorem card_solid_next (hv : LinearIndependent ℚ v) (n : ℕ) :
    (solid v n + moves v).card = (n+1+d).choose d := by
  rw [← solid_succ, card_solid hv]

end Simplex

end ComplexGap


end Directions.Critical
