/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountSelect
public import Mathlib.Combinatorics.Colex

/-!
# From a computation with lists to a family of sets
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


namespace Count

def mask (A : Finset ℕ) : ℕ := ∑ n ∈ A, 2^n

theorem mask_inj : Function.Injective mask := equivBitIndices.symm.injective

def Best (gal : Bool) (i : Fin 5) (S : Finset ℕ) : Prop :=
  ∀ k ∈ powers gal i, ∀ j : Fin 4, mask S ≤ ∑ n ∈ S, 2^(act i k j n)

def good (gal : Bool) (i : Fin 5) (d : ℕ) : Finset (Finset ℕ) :=
  ((labels i).powersetCard d).filter (Best gal i)

theorem mem_good {gal : Bool} {i : Fin 5} {d : ℕ} {S : Finset ℕ} :
    S ∈ good gal i d ↔ S ⊆ labels i ∧ S.card=d ∧ Best gal i S := by
  simp only [good,mem_filter,mem_powersetCard,and_assoc]

theorem score_eq (f : ℕ → ℕ) (xs : List ℕ) (hn : xs.Nodup) :
    score f xs = ∑ n ∈ xs.toFinset, 2^(f n) := by
  induction xs with
  | nil => simp [score]
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rw [score,ih hn,List.toFinset_cons,sum_insert (by simpa using ha)]

theorem test_iff (gal : Bool) (i : Fin 5) (xs : List ℕ) (hn : xs.Nodup) :
    test gal i xs = true ↔ Best gal i xs.toFinset := by
  have hu : ∀ j : Fin 4, j ∈ ([0,1,2,3] : List (Fin 4)) := by decide
  simp only [test,List.all_eq_true,decide_eq_true_eq,score_eq _ xs hn,id_eq,Best,mask]
  exact ⟨fun h k hk j => h k hk j (hu j),fun h k hk j _ => h k hk j⟩

theorem verified (gal : Bool) (i : Fin 5) (d : ℕ) :
    (good gal i d).card = tally gal i d := by
  unfold good tally
  rw [select_eq d _ _ (Best gal i) (alpha i).1 (fun ys hn _ => test_iff gal i ys hn),
    (alpha i).2]

end Count

end Fourteen
