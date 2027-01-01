/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderBuckets
public import Odd31.Order.OrderTailBuckets
public import Odd31.Order.OrderCritical

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

theorem tied_energy_ne :
    ∀ p ∈ allTies, energy (board sporadics p.1) ≠ energy (board sporadics p.2) := by
  intro p hp
  rcases List.mem_append.mp hp with hs|ha
  · exact symmetric_apart p hs
  obtain rfl := List.mem_singleton.mp ha
  change energy (board sporadics 114) ≠ energy (board sporadics 115)
  rw [board,board,sporadics,List.getElem?_append_right (by rw [catalogue_length];decide :
    catalogue.length ≤ 114),List.getElem?_append_right (by rw [catalogue_length];decide :
    catalogue.length ≤ 115),catalogue_length]
  exact Cubic.tripod_energy_ne

variable {i j : ℕ} {P Q : Finset ℂ}

theorem ordered_apart (hi : sporadics[i]? = some P) (hj : sporadics[j]? = some Q)
    (hij : i < j) (hs : score P = score Q) : energy P ≠ energy Q := by
  have hm := tie_mem hi hj hij hs
  rw [sporadics,List.map_append,catalogue_scores,asymmetric_scores,all_ties] at hm
  have h := tied_energy_ne (i,j) hm
  simpa only [board,hi,hj,Option.getD_some] using h

theorem rigid (hp : P ∈ sporadics) (hq : Q ∈ sporadics)
    (hs : score P = score Q) (he : energy P = energy Q) : P = Q := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  rcases lt_trichotomy i j with h|h|h
  · exact (ordered_apart hi hj h hs he).elim
  · subst i
    exact Option.some.inj (hi.symm.trans hj)
  exact (ordered_apart hj hi h hs.symm he.symm).elim

end OrderTypes

open OrderTypes

variable {P Q : Finset ℂ}

/-- The two elementary integers separate the 117 affine classes. -/
theorem Sporadic.rigid (hp : Sporadic P) (hq : Sporadic Q)
    (hs : score P = score Q) (he : energy P = energy Q) :
    ∃ F : PlaneMap, P.image F = Q := by
  obtain ⟨X,hX,F,rfl⟩ := hp
  obtain ⟨Y,hY,G,rfl⟩ := hq
  have ht : P.image F = Q.image G := by
    apply OrderTypes.rigid hX hY
    · rw [←invariant (sameOrder_image P F),←invariant (sameOrder_image Q G),hs]
    rw [energy_image,energy_image,he]
  exact affineClass_eq.mp ((affineClass_eq.mpr ⟨F,ht⟩).trans (affineClass_image Q G))

theorem sporadic_invariants_iff (hp : Critical P) (hf : ¬FourFamilies P)
    (hq : Critical Q) (hg : ¬FourFamilies Q) :
    (score P = score Q ∧ energy P = energy Q) ↔ ∃ F : PlaneMap, P.image F = Q := by
  refine ⟨fun h => (sporadic_iff.mp ⟨hp,hf⟩).rigid (sporadic_iff.mp ⟨hq,hg⟩) h.1 h.2,?_⟩
  rintro ⟨F,rfl⟩
  exact ⟨invariant (sameOrder_image P F),(energy_image P F).symm⟩

theorem sporadic_parallel_iff (hp : Critical P) (hf : ¬FourFamilies P)
    (hq : Critical Q) (hg : ¬FourFamilies Q) :
    ParallelOrder P Q ↔ ∃ F : PlaneMap, P.image F = Q := by
  refine ⟨fun h => (sporadic_invariants_iff hp hf hq hg).mp
    ⟨invariant h.order,energy_invariant h⟩,?_⟩
  rintro ⟨F,rfl⟩
  exact (chordOrder_image P F).parallel

theorem sporadic_chord_iff (hp : Critical P) (hf : ¬FourFamilies P)
    (hq : Critical Q) (hg : ¬FourFamilies Q) :
    ChordOrder P Q ↔ ∃ F : PlaneMap, P.image F = Q := by
  refine ⟨fun h => (sporadic_parallel_iff hp hf hq hg).mp h.parallel,?_⟩
  rintro ⟨F,rfl⟩
  exact chordOrder_image P F

end Directions.Critical
