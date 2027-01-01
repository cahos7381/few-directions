/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoInventory

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! The finite correction counts the representatives at each signed
group order. For ordinary type it keeps each side score just once. -/

open OrderTypes.Census

def entries := Census.stats.zip sporadicStats

def selection (N : ℕ) (p : ℕ × ℕ) :=
  entries.filter fun e => e.1.1 == 2*N+1 && e.2 == p

def extraPart (full : Bool) (N : ℕ) (p : ℕ × ℕ) :=
  let L := selection N p
  if full then L.length else (L.map (fun e => e.1.2)).toFinset.card

def examples (N : ℕ) (p : ℕ × ℕ) :=
  sporadics.filter fun P => P.card == 2*N+1 && stats P == p

def extraCodes (full : Bool) (N : ℕ) (p : ℕ × ℕ) :=
  ((examples N p).map (typeCode full)).toFinset

variable {P Q : Finset ℂ} {N : ℕ} {full : Bool} {p : ℕ × ℕ} {t : TypeCode}

theorem entries_eq : entries = sporadics.map (fun P => (stat P,stats P)) := by
  rw [entries,←stats_ok,←finite_results.numbers,List.zip_map']

theorem selection_eq (N : ℕ) (p : ℕ × ℕ) :
    selection N p = (examples N p).map (fun P => (stat P,stats P)) := by
  rw [selection,entries_eq,List.filter_map]
  rfl

theorem examples_iff :
    P ∈ examples N p ↔ P ∈ sporadics ∧ P.card=2*N+1 ∧ stats P=p := by
  simp only [examples,List.mem_filter,Bool.and_eq_true,beq_iff_eq]

theorem examples_order (N : ℕ) (p : ℕ × ℕ) :
    (examples N p).map (typeCode false) =
      ((selection N p).map (fun e => e.1.2)).map (fun z => TypeCode.sporadic (2*N+1) z 0) := by
  rw [selection_eq,List.map_map,List.map_map]
  apply List.map_congr_left
  intro P hp
  obtain ⟨hm,hn,_⟩ := examples_iff.mp hp
  rw [typeCode_out (sporadics_valid hm).2,hn]
  rfl

theorem extraCodes_count (full : Bool) (N : ℕ) (p : ℕ × ℕ) :
    (extraCodes full N p).card = extraPart full N p := by
  rw [extraCodes,extraPart]
  cases full
  · have hi : Function.Injective (fun z => TypeCode.sporadic (2*N+1) z 0) :=
      fun _ _ h => (TypeCode.sporadic.inj h).2.1
    rw [examples_order,List.toFinset_map,card_image_of_injective _ hi]
    rfl
  have hi : Set.InjOn (typeCode true) (↑(examples N p).toFinset : Set (Finset ℂ)) := by
    intro X hx Y hy he
    have ha := (examples_iff.mp (List.mem_toFinset.mp hx)).1
    have hb := (examples_iff.mp (List.mem_toFinset.mp hy)).1
    exact representatives_parallel ha hb ((odd_parallel_type_iff
      (sporadics_valid ha).1 (sporadics_valid hb).1).mpr he)
  have hn : (examples N p).Nodup := sporadics_nodup.filter _
  rw [List.toFinset_map,card_image_of_injOn hi,List.toFinset_card_of_nodup hn,
    selection_eq]
  simp only [ite_true,List.length_map]

theorem extraCodes_iff : t ∈ extraCodes full N p ↔
    ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧ P.card=2*N+1 ∧ stats P=p ∧ typeCode full P=t := by
  rw [extraCodes,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨P,hp,rfl⟩
    obtain ⟨hm,hc,he⟩ := examples_iff.mp hp
    exact ⟨P,(sporadics_valid hm).1,(sporadics_valid hm).2,hc,he,rfl⟩
  rintro ⟨P,hp,hf,hc,he,rfl⟩
  obtain ⟨Q,hq,F,rfl⟩ := sporadic_iff.mp ⟨hp,hf⟩
  refine ⟨_,examples_iff.mpr ⟨hq,by rw [card_image_of_injective _ F.injective,hc],
    (stats_same (sameOrder_image P F).symm).trans he⟩,?_⟩
  have hv := (sporadics_valid hq).1
  cases full
  · exact (odd_order_type_iff hv hp).mp (sameOrder_image P F).symm
  exact (odd_chord_type_iff hv hp).mp (chordOrder_image P F).symm

theorem extraPart_zero (full : Bool) (hn : 25≤N) (p : ℕ × ℕ) : extraPart full N p=0 := by
  have hs : extraCodes full N p ⊆ extraSet full N := by
    intro t ht
    obtain ⟨P,hc,hf,ha,_,he⟩ := extraCodes_iff.mp ht
    exact extra_critical_iff.mpr ⟨P,hc,hf,ha,he⟩
  have ht := card_le_card hs
  rw [extraCodes_count,Census.extra_card,extra_zero full hn] at ht
  exact Nat.eq_zero_of_le_zero ht

end Symmetry

end Directions.Critical
