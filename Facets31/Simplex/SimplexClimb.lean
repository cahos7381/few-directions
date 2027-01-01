/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexPeel
public import Mathlib.LinearAlgebra.Dual.Lemmas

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

variable [DecidableEq V] {w : Fin (d+1) → V} {a b o : V}
variable {g : V →ₗ[ℚ] ℚ}

theorem solid_weight_le (hg : ∀ i, g (v i) = 1) (ha : a ∈ solid v n) :
    g a ≤ (n:ℚ) := by
  induction n generalizing a with
  | zero =>
    rw [solid_zero, Finset.mem_zero] at ha
    simp [ha]
  | succ n ih =>
    rw [solid_succ] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp ha
    rw [map_add, Nat.cast_succ]
    apply add_le_add (ih hx)
    rcases mem_moves.mp hy with rfl | ⟨i, rfl⟩
    · simp
    · exact (hg i).le

theorem solid_shrink (hg : ∀ i, g (v i) = 1) (ha : a ∈ solid v (n+1))
    (hw : g a ≤ (n:ℚ)) : a ∈ solid v n := by
  induction n generalizing a with
  | zero =>
    rw [solid_succ, solid_zero, zero_add] at ha
    rcases mem_moves.mp ha with rfl | ⟨i, rfl⟩
    · simp
    · rw [hg, Nat.cast_zero] at hw
      norm_num at hw
  | succ n ih =>
    rw [solid_succ] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp ha
    rcases mem_moves.mp hy with rfl | ⟨i, rfl⟩
    · simpa using hx
    · rw [map_add, hg, Nat.cast_succ] at hw
      rw [solid_succ]
      exact add_mem_add (ih hx (by linarith)) (mem_moves.mpr (Or.inr ⟨i, rfl⟩))

/-- If a point of a complete simplex can take one nonzero step while
remaining inside, it can take all such steps. -/
theorem solid_exchange (hv : LinearIndependent ℚ v) {i : Fin d}
    (ha : a ∈ solid v n) (hi : a + v i ∈ solid v n) (j : Fin d) :
    a + v j ∈ solid v n := by
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_eq_one (hv.linearIndepOn Set.univ)
  have h₁ := fun i => hg i (Set.mem_univ i)
  have hle := solid_weight_le h₁ hi
  rw [map_add, h₁] at hle
  cases n with
  | zero =>
    rw [solid_zero, Finset.mem_zero] at ha
    simp [ha] at hle
    norm_num at hle
  | succ n =>
    rw [Nat.cast_succ] at hle
    rw [solid_succ]
    exact add_mem_add (solid_shrink h₁ ha (by linarith))
      (mem_moves.mpr (Or.inr ⟨j, rfl⟩))

theorem translated_exchange (hv : LinearIndependent ℚ v) {i : Fin d}
    (ha : a ∈ solid v n + {o}) (hi : a + v i ∈ solid v n + {o}) (j : Fin d) :
    a + v j ∈ solid v n + {o} := by
  obtain ⟨b, hb, p, hp, rfl⟩ := mem_add.mp ha
  obtain ⟨c, hc, q, hq, he⟩ := mem_add.mp hi
  rw [mem_singleton.mp hp, mem_singleton.mp hq, add_right_comm b] at he
  rw [add_right_cancel he] at hc
  rw [add_right_comm]
  exact add_mem_add (solid_exchange hv hb hc j) hp

/-- The forced predecessors propagate a complete bottom simplex to a
complete simplex in the ambient lattice. -/
theorem climb (hd : 0 < d) (hw : LinearIndependent ℚ w)
    (hf : g (w 0) = 1) (hg : ∀ i : Fin d, g (w i.succ) = 0)
    (hA : A.card = (n+(d+1)).choose (d+1))
    (h : ∀ a ∈ A, a ∉ solid (w ∘ Fin.succ) n + {o} →
      ∃ b ∈ A, b + w 0 = a ∧ ∀ i : Fin d, b + w i.succ ∈ A) :
    A = solid w n + {o} := by
  apply eq_of_subset_of_card_le _ (by rw [card_add_singleton, card_solid hw, hA])
  let bad := A.filter (fun a => a ∉ solid w n + {o})
  by_contra hs
  obtain ⟨u, hu, hu'⟩ := not_subset.mp hs
  obtain ⟨a, ha, hmin⟩ := bad.exists_min_image g ⟨u, mem_filter.mpr ⟨hu, hu'⟩⟩
  obtain ⟨ha, hn⟩ := mem_filter.mp ha
  have hgood : ∀ a' ∈ A, g a' < g a → a' ∈ solid w n + {o} := by
    intro a' ha' hlt
    exact by_contra fun hh => hlt.not_ge (hmin a' (mem_filter.mpr ⟨ha', hh⟩))
  have hL : solid (w ∘ Fin.succ) n + {o} ⊆ solid w n + {o} :=
    add_subset_add (nsmul_subset_nsmul_left (submoves w)) (Subset.refl _)
  obtain ⟨b, hb, rfl, hi⟩ := h a ha (fun hm => hn (hL hm))
  let i : Fin d := ⟨0, hd⟩
  apply hn
  apply translated_exchange hw (hgood b hb (by rw [map_add, hf]; linarith)) _ 0 (i := i.succ)
  exact hgood _ (hi i) (by rw [map_add, map_add, hf, hg]; linarith)

end Simplex

end ComplexGap


end Directions.Critical
