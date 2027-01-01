/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderFamilyCode

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Complete, repetition-free classification of three notions of
combinatorial equivalence for odd direction-critical configurations. -/

open OrderTypes

inductive TypeCode where
  | family (t : FamilyCode)
  | sporadic (n : ℕ) (sideCount parallelCount : ℤ)
  deriving DecidableEq, Repr

def TypeCode.size : TypeCode → ℕ
  | .family t => t.size
  | .sporadic n _ _ => n

/-- A code for ordinary order type when full is false, and for the
order type with parallel classes when full is true. -/
def typeCode (full : Bool) (P : Finset ℂ) : TypeCode :=
  if h : FourFamilies P then .family ((FamilyKey.of_four h).choose.signature full)
  else .sporadic P.card (score P) (if full then energy P else 0)

variable {P Q : Finset ℂ} {k : FamilyKey}

theorem FamilyKey.Realizes.typeCode_eq (h : k.Realizes P) (full : Bool) :
    typeCode full P = .family (k.signature full) := by
  rw [typeCode,dite_eq_left h.four,(FamilyKey.of_four h.four).choose_spec.unique h]

theorem typeCode_out (hf : ¬FourFamilies P) (full : Bool) :
    typeCode full P = .sporadic P.card (score P) (if full then energy P else 0) :=
  dite_eq_right hf

theorem typeCode_size (full : Bool) (P : Finset ℂ) : (typeCode full P).size=P.card := by
  by_cases hf : FourFamilies P
  · obtain ⟨k,hk⟩ := FamilyKey.of_four hf
    rw [hk.typeCode_eq,TypeCode.size,k.signature_size]
    obtain ⟨F,he⟩ := hk
    rw [←he,card_image_of_injective _ F.injective]
  rw [typeCode_out hf,TypeCode.size]

theorem typeCode_agree {full : Bool} (he : typeCode full P = typeCode full Q) :
    FourFamilies P ↔ FourFamilies Q := by
  by_cases hf : FourFamilies P
  · by_cases hg : FourFamilies Q
    · exact iff_of_true hf hg
    obtain ⟨k,hk⟩ := FamilyKey.of_four hf
    rw [hk.typeCode_eq,typeCode_out hg] at he
    contradiction
  by_cases hg : FourFamilies Q
  · obtain ⟨k,hk⟩ := FamilyKey.of_four hg
    rw [hk.typeCode_eq,typeCode_out hf] at he
    contradiction
  exact iff_of_false hf hg

theorem SameOrder.card (h : SameOrder P Q) : P.card = Q.card := by
  obtain ⟨_,hf⟩ := System.oriented_of_same h
  exact hf.card

theorem odd_order_type_iff (hp : Critical P) (hq : Critical Q) :
    SameOrder P Q ↔ typeCode false P = typeCode false Q := by
  constructor
  · intro h
    by_cases hf : FourFamilies P
    · obtain ⟨k,hk⟩ := FamilyKey.of_four hf
      obtain ⟨l,hl⟩ := FamilyKey.of_four ((h.four_iff hp hq).mp hf)
      rw [hk.typeCode_eq,hl.typeCode_eq,(hk.order_iff hl).mp h]
    have hg := (h.four_iff hp hq).not.mp hf
    rw [typeCode_out hf,typeCode_out hg,h.card,invariant h]
    rfl
  intro he
  have hs := typeCode_agree he
  by_cases hf : FourFamilies P
  · obtain ⟨k,hk⟩ := FamilyKey.of_four hf
    obtain ⟨l,hl⟩ := FamilyKey.of_four (hs.mp hf)
    rw [hk.typeCode_eq,hl.typeCode_eq,TypeCode.family.injEq] at he
    exact (hk.order_iff hl).mpr he
  have hg := hs.not.mp hf
  rw [typeCode_out hf,typeCode_out hg,TypeCode.sporadic.injEq] at he
  exact (sporadic_order_iff hp hf hq hg).mpr he.2.1

theorem ParallelOrder.code_eq (h : ParallelOrder P Q) (hp : Critical P) (hq : Critical Q) :
    typeCode true P = typeCode true Q := by
  by_cases hf : FourFamilies P
  · obtain ⟨k,hk⟩ := FamilyKey.of_four hf
    obtain ⟨l,hl⟩ := FamilyKey.of_four ((h.order.four_iff hp hq).mp hf)
    rw [hk.typeCode_eq,hl.typeCode_eq,(hk.parallel_iff hl).mp h]
  have hg := (h.order.four_iff hp hq).not.mp hf
  rw [typeCode_out hf,typeCode_out hg,h.order.card,invariant h.order,energy_invariant h]

theorem chord_of_code_eq (hp : Critical P) (hq : Critical Q)
    (he : typeCode true P = typeCode true Q) : ChordOrder P Q := by
  have hs := typeCode_agree he
  by_cases hf : FourFamilies P
  · obtain ⟨k,hk⟩ := FamilyKey.of_four hf
    obtain ⟨l,hl⟩ := FamilyKey.of_four (hs.mp hf)
    rw [hk.typeCode_eq,hl.typeCode_eq,TypeCode.family.injEq] at he
    exact (hk.chord_iff hl).mpr he
  have hg := hs.not.mp hf
  rw [typeCode_out hf,typeCode_out hg,TypeCode.sporadic.injEq] at he
  exact (sporadic_chord_iff hp hf hq hg).mpr ((sporadic_invariants_iff hp hf hq hg).mp he.2)

theorem odd_parallel_type_iff (hp : Critical P) (hq : Critical Q) :
    ParallelOrder P Q ↔ typeCode true P = typeCode true Q :=
  ⟨fun h => h.code_eq hp hq,fun h => (chord_of_code_eq hp hq h).parallel⟩

theorem odd_chord_type_iff (hp : Critical P) (hq : Critical Q) :
    ChordOrder P Q ↔ typeCode true P = typeCode true Q :=
  ⟨fun h => h.parallel.code_eq hp hq,chord_of_code_eq hp hq⟩

/-- This asserts the existence of the appropriate bijections. It does
not require every witness for the first relation to preserve all signs. -/
theorem odd_parallel_chord_iff (hp : Critical P) (hq : Critical Q) :
    ParallelOrder P Q ↔ ChordOrder P Q :=
  (odd_parallel_type_iff hp hq).trans (odd_chord_type_iff hp hq).symm

end Directions.Critical
