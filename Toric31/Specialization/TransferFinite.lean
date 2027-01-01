/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferEliminate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! A finite certificate for solvability of a truth pattern. The
source and target may be different infinite fields. -/

variable {R I J K L α : Type*} [CommRing R] [Field K] [Field L]
  [_root_.Infinite K] [_root_.Infinite L] [Fintype J]

theorem finite_test (φ : R →+* K) (s : Finset I) (a : J → I → R)
    (b : J → R) (u : J → Prop) :
    ∃ C : Finset R, ∀ ψ : R →+* L, (∀ x∈C, ψ x=0 ↔ φ x=0) →
      (soluble ψ s a b u ↔ soluble φ s a b u) := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨univ.image b,fun ψ h => ?_⟩
    rw [empty,empty]
    exact forall_congr' fun j => by rw [h _ (mem_image_of_mem _ (mem_univ j))]
  | @insert i s hi ih =>
    by_cases hp : ∃ p, u p ∧ φ (a p i)≠0
    · obtain ⟨p,hp,h⟩ := hp
      obtain ⟨C,hC⟩ := ih (pivot a i p) (cross a i p b)
      refine ⟨insert (a p i) C,fun ψ hh => ?_⟩
      have h' : ψ (a p i)≠0 := mt (hh _ (mem_insert_self ..)).mp h
      rw [eliminate hi hp h',eliminate hi hp h]
      exact hC ψ (fun x hx => hh x (mem_insert_of_mem hx))
    let z (j : J) := φ (a j i)=0
    have hu (j : J) (hj : u j) : z j := by_contra fun h => hp ⟨j,hj,h⟩
    obtain ⟨C,hC⟩ := ih (trim z a) (rhs z b)
    refine ⟨C∪univ.image (fun j => a j i),fun ψ hh => ?_⟩
    have hz (j : J) : ψ (a j i)=0 ↔ z j :=
      hh _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
    rw [skip_column hi hz hu,skip_column hi (fun _ => Iff.rfl) hu]
    exact hC ψ (fun x hx => hh x (mem_union_left _ hx))

theorem along (φ : R →+* K) {l : Filter α} (ψ : α → R →+* L)
    (h : ∀ x, ∀ᶠ n in l, ψ n x=0 ↔ φ x=0) (s : Finset I)
    (a : J → I → R) (b : J → R) (u : J → Prop) :
    ∀ᶠ n in l, soluble (ψ n) s a b u ↔ soluble φ s a b u := by
  obtain ⟨C,hC⟩ := finite_test (L:=L) φ s a b u
  have he : ∀ᶠ n in l, ∀ x∈C, ψ n x=0 ↔ φ x=0 :=
    (Filter.eventually_all_finite C.finite_toSet).mpr (fun x _ => h x)
  exact he.mono fun n hn => hC _ hn

end Directions.Critical.ComplexGap.Transfer
