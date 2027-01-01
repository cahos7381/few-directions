/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderSums
public import Odd31.Order.OrderExtras

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Census

/-! A finite, exhaustive set of codes for each size. -/

variable {P Q : Finset ℂ} {N : ℕ} {full : Bool} {t : TypeCode}

def extraSet (full : Bool) (N : ℕ) : Finset TypeCode :=
  ((chosen N).map (typeCode full)).toFinset

def codes (full : Bool) (N : ℕ) : Finset TypeCode :=
  (inventory full N).image TypeCode.family ∪ extraSet full N

theorem chosen_iff : P ∈ chosen N ↔ P ∈ sporadics ∧ P.card=2*N+1 := by
  rw [chosen,List.mem_filter,beq_iff_eq]

theorem extra_iff : t ∈ extraSet full N ↔
    ∃ P ∈ sporadics, P.card=2*N+1 ∧ typeCode full P=t := by
  rw [extraSet,List.mem_toFinset,List.mem_map]
  simp only [chosen_iff,and_assoc]

theorem ordinary_codes (N : ℕ) : (chosen N).map (typeCode false) =
    ((slice N).map Prod.snd).map (fun z => TypeCode.sporadic (2*N+1) z 0) := by
  rw [slice_eq,List.map_map,List.map_map]
  apply List.map_congr_left
  intro P hp
  obtain ⟨hp,hn⟩ := chosen_iff.mp hp
  rw [typeCode_out (sporadics_valid hp).2,hn]
  rfl

theorem extra_card (full : Bool) (N : ℕ) : (extraSet full N).card = extraCount full N := by
  rw [←tally_eq,extraSet]
  cases full with
  | false =>
    have hi : Function.Injective (fun z => TypeCode.sporadic (2*N+1) z 0) :=
      fun _ _ h => (TypeCode.sporadic.inj h).2.1
    rw [ordinary_codes,List.toFinset_map,card_image_of_injective _ hi]
    rfl
  | true =>
    have hi : Set.InjOn (typeCode true) (↑(chosen N).toFinset : Set (Finset ℂ)) := by
      intro X hx Y hy he
      have ha := (chosen_iff.mp (List.mem_toFinset.mp hx)).1
      have hb := (chosen_iff.mp (List.mem_toFinset.mp hy)).1
      exact representatives_parallel ha hb ((odd_parallel_type_iff
        (sporadics_valid ha).1 (sporadics_valid hb).1).mpr he)
    have hn : (chosen N).Nodup := sporadics_nodup.filter _
    rw [List.toFinset_map,card_image_of_injOn hi,List.toFinset_card_of_nodup hn,tally,
      slice_eq,List.length_map]
    rfl

theorem codes_card (full : Bool) (hn : 2≤N) : (codes full N).card =
    familyCount full N + extraCount full N := by
  have hd : Disjoint ((inventory full N).image TypeCode.family) (extraSet full N) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨c,_,rfl⟩ := mem_image.mp ht
    obtain ⟨P,hp,_,he⟩ := extra_iff.mp hu
    rw [typeCode_out (sporadics_valid hp).2] at he
    contradiction
  rw [codes,card_union_of_disjoint hd,card_image_of_injective _ (show Function.Injective TypeCode.family
    from fun _ _ => TypeCode.family.inj),
    count_forms full hn,extra_card]

theorem family_iff (hn : 2≤N) :
    t ∈ (inventory full N).image TypeCode.family ↔
      ∃ P : Finset ℂ, FourFamilies P ∧ P.card=2*N+1 ∧ typeCode full P=t := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨k,hk,rfl⟩ := (mem_inventory hn).mp hc
    exact ⟨k.model,k.realizes_self.four,hk,k.realizes_self.typeCode_eq full⟩
  rintro ⟨P,hp,hc,rfl⟩
  obtain ⟨k,hk⟩ := FamilyKey.of_four hp
  rw [hk.typeCode_eq]
  refine mem_image.mpr ⟨_,(mem_inventory hn).mpr ⟨k,?_,rfl⟩,rfl⟩
  exact hk.chord.parallel.order.card.symm.trans hc

theorem extra_critical_iff :
    t ∈ extraSet full N ↔
      ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧ P.card=2*N+1 ∧ typeCode full P=t := by
  rw [extra_iff]
  constructor
  · rintro ⟨P,hp,hc,rfl⟩
    exact ⟨P,(sporadics_valid hp).1,(sporadics_valid hp).2,hc,rfl⟩
  rintro ⟨P,hp,hf,hc,rfl⟩
  obtain ⟨Q,hq,F,rfl⟩ := sporadic_iff.mp ⟨hp,hf⟩
  refine ⟨_,hq,by rw [card_image_of_injective _ F.injective,hc],?_⟩
  have hv := (sporadics_valid hq).1
  cases full
  · exact (odd_order_type_iff hv hp).mp (sameOrder_image P F).symm
  exact (odd_chord_type_iff hv hp).mp (chordOrder_image P F).symm

theorem codes_iff (hn : 2≤N) : t ∈ codes full N ↔
    ∃ P : Finset ℂ, Critical P ∧ P.card=2*N+1 ∧ typeCode full P=t := by
  rw [codes,mem_union,family_iff hn,extra_critical_iff]
  constructor
  · rintro (⟨P,hp,hc,rfl⟩|⟨P,hp,_,hc,rfl⟩)
    · exact ⟨P,hp.critical,hc,rfl⟩
    exact ⟨P,hp,hc,rfl⟩
  rintro ⟨P,hp,hc,rfl⟩
  by_cases hf : FourFamilies P
  · exact Or.inl ⟨P,hf,hc,rfl⟩
  exact Or.inr ⟨P,hp,hf,hc,rfl⟩

end Census

end OrderTypes

end Directions.Critical
