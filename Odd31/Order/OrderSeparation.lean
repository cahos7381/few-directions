/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderSymmetricGuard
public import Odd31.Order.OrderAsymGuard
public import Odd31.Order.OrderRigidity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open OrderTypes

variable {P Q : Finset ℂ}

theorem FamilyKey.Realizes.chord {k : FamilyKey} (h : k.Realizes P) :
    ChordOrder P k.model := by
  obtain ⟨F,he⟩ := h
  rw [←he]
  exact chordOrder_image P F

theorem representatives_separate (hp : P ∈ sporadics) (k : FamilyKey)
    (he : SameOrder P k.model) : False := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨hb,hg⟩ := Check.catalogue_guard h
    exact hg.not_family (sporadics_valid hp).1 (sporadics_valid hp).2 hb k he
  obtain ⟨Q,hq,hh,hb,hg⟩ := Check.asymmetric_guard h
  have hu := sporadics_valid (P:=Q) (List.mem_append_right _ hq)
  exact hg.not_family hu.1 hu.2 hb k (hh.symm.trans he)

theorem Sporadic.no_family (hp : Sporadic P) (hf : FourFamilies Q) (h : SameOrder P Q) :
    False := by
  obtain ⟨X,hX,F,rfl⟩ := hp
  obtain ⟨k,hk⟩ := FamilyKey.of_four hf
  exact representatives_separate hX k ((sameOrder_image P F).symm.trans
    (h.trans hk.chord.parallel.order))

/-- On critical configurations the distinction between the four infinite
families and the sporadic list is visible in the ordinary order type. -/
theorem SameOrder.four_iff (h : SameOrder P Q) (hp : Critical P) (hq : Critical Q) :
    FourFamilies P ↔ FourFamilies Q := by
  constructor
  · intro he
    by_contra hn
    exact (sporadic_iff.mp ⟨hq,hn⟩).no_family he h.symm
  intro he
  by_contra hn
  exact (sporadic_iff.mp ⟨hp,hn⟩).no_family he h

theorem representatives_parallel (hp : P ∈ sporadics) (hq : Q ∈ sporadics)
    (h : ParallelOrder P Q) : P = Q :=
  rigid hp hq (invariant h.order) (energy_invariant h)

theorem sporadics_parallel_count : (sporadics.map parallelType).toFinset.card = 117 := by
  have h : Set.InjOn parallelType (↑sporadics.toFinset : Set (Finset ℂ)) := by
    intro X hx Y hy he
    exact representatives_parallel (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
      (parallelType_eq.mp he)
  rw [List.toFinset_map,card_image_of_injOn h,List.toFinset_card_of_nodup sporadics_nodup,
    sporadics_length]

theorem sporadics_chord_count : (sporadics.map chordType).toFinset.card = 117 := by
  have h : Set.InjOn chordType (↑sporadics.toFinset : Set (Finset ℂ)) := by
    intro X hx Y hy he
    exact representatives_parallel (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
      (chordType_eq.mp he).parallel
  rw [List.toFinset_map,card_image_of_injOn h,List.toFinset_card_of_nodup sporadics_nodup,
    sporadics_length]

end Directions.Critical
