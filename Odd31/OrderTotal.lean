/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderCensus

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exact counts of order types and chord types of odd direction-critical
sets, with no lower threshold apart from the necessary five points. -/

open OrderTypes OrderTypes.Census

variable {N : ℕ} {α : Type*}

def oddTypes (g : Finset ℂ → α) (N : ℕ) : Set α :=
  {t | ∃ P : Finset ℂ, Critical P ∧ P.card=2*N+1 ∧ g P=t}

theorem oddTypes_ncard (full : Bool) (g : Finset ℂ → α)
    (he : ∀ {P Q : Finset ℂ}, Critical P → Critical Q →
      (g P = g Q ↔ typeCode full P = typeCode full Q)) (hn : 2≤N) :
    (oddTypes g N).ncard = familyCount full N + extraCount full N := by
  rw [←codes_card full hn,←Set.ncard_coe_finset]
  symm
  have hs (t : TypeCode) (ht : t ∈ (↑(Census.codes full N) : Set TypeCode)) :=
    (codes_iff hn).mp ht
  let f (t : TypeCode) (ht : t ∈ (↑(Census.codes full N) : Set TypeCode)) :=
    g (hs t ht).choose
  apply Set.ncard_congr f
  · intro t ht
    obtain ⟨hp,hc,_⟩ := (hs t ht).choose_spec
    exact ⟨_,hp,hc,rfl⟩
  · intro t u ht hu h
    obtain ⟨hp,_,et⟩ := (hs t ht).choose_spec
    obtain ⟨hq,_,eu⟩ := (hs u hu).choose_spec
    exact et.symm.trans (((he hp hq).mp h).trans eu)
  rintro _ ⟨P,hp,hc,rfl⟩
  have ht : typeCode full P ∈ (↑(Census.codes full N) : Set TypeCode) :=
    (codes_iff hn).mpr ⟨P,hp,hc,rfl⟩
  obtain ⟨hq,_,eu⟩ := (hs _ ht).choose_spec
  exact ⟨_,ht,(he hq hp).mpr eu⟩

theorem odd_order_type_count (hn : 2≤N) :
    (oddTypes orderType N).ncard = familyCount false N + extraCount false N :=
  oddTypes_ncard false orderType (fun hp hq => orderType_eq.trans (odd_order_type_iff hp hq)) hn

theorem odd_parallel_type_count (hn : 2≤N) :
    (oddTypes parallelType N).ncard = familyCount true N + extraCount true N :=
  oddTypes_ncard true parallelType
    (fun hp hq => parallelType_eq.trans (odd_parallel_type_iff hp hq)) hn

theorem odd_chord_type_count (hn : 2≤N) :
    (oddTypes chordType N).ncard = familyCount true N + extraCount true N :=
  oddTypes_ncard true chordType (fun hp hq => chordType_eq.trans (odd_chord_type_iff hp hq)) hn

/-- For at least 51 points, there is no sporadic correction. -/
theorem large_order_type_count (hn : 25≤N) :
    (oddTypes orderType N).ncard = N+N^2/4 := by
  rw [odd_order_type_count (by omega),extra_zero false hn,add_zero]
  simp [familyCount,show N≠2 by omega,show N≠3 by omega]

theorem large_parallel_type_count (hn : 25≤N) :
    (oddTypes parallelType N).ncard = N^2/2+1 := by
  rw [odd_parallel_type_count (by omega),extra_zero true hn,add_zero]
  simp [familyCount,show N≠2 by omega,show N≠3 by omega]

theorem large_chord_type_count (hn : 25≤N) :
    (oddTypes chordType N).ncard = N^2/2+1 := by
  rw [odd_chord_type_count (by omega),extra_zero true hn,add_zero]
  simp [familyCount,show N≠2 by omega,show N≠3 by omega]

end Directions.Critical
