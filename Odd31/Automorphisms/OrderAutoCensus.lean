/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoExtras

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! Exact signed symmetry counts per combinatorial type and odd cardinality. -/

open OrderTypes.Census

def classified (full : Bool) (N : ℕ) (p : ℕ × ℕ) : Finset TypeCode :=
  ((inventory full N).filter (fun t => familyStats t=p)).image TypeCode.family ∪
  extraCodes full N p

variable {N : ℕ} {t : TypeCode} {full : Bool} {p : ℕ × ℕ}

theorem classified_card (full : Bool) (hn : 2≤N) (p : ℕ × ℕ) :
    (classified full N p).card = familyPart full N p + extraPart full N p := by
  have hd : Disjoint (((inventory full N).filter (fun t => familyStats t=p)).image
      TypeCode.family) (extraCodes full N p) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨c,_,rfl⟩ := mem_image.mp ht
    obtain ⟨P,_,hf,_,_,he⟩ := extraCodes_iff.mp hu
    rw [typeCode_out hf] at he
    contradiction
  rw [classified,card_union_of_disjoint hd,
    card_image_of_injective _ (show Function.Injective TypeCode.family
      from fun _ _ => TypeCode.family.inj),family_count full hn,extraCodes_count]

theorem classified_iff (hn : 2≤N) : t ∈ classified full N p ↔
    ∃ P : Finset ℂ, Critical P ∧ P.card=2*N+1 ∧ stats P=p ∧ typeCode full P=t := by
  rw [classified,mem_union,mem_image,extraCodes_iff]
  constructor
  · rintro (⟨c,hc,rfl⟩|⟨P,hp,_,hc,he,rfl⟩)
    · obtain ⟨hm,he⟩ := mem_filter.mp hc
      obtain ⟨k,hk,rfl⟩ := (mem_inventory hn).mp hm
      exact ⟨_,k.model_critical,hk,(stats_family k.realizes_self full).trans he,
        k.realizes_self.typeCode_eq full⟩
    exact ⟨P,hp,hc,he,rfl⟩
  rintro ⟨P,hp,hc,he,rfl⟩
  by_cases hf : FourFamilies P
  · obtain ⟨k,hk⟩ := FamilyKey.of_four hf
    have hm : k.signature full ∈ inventory full N :=
      (mem_inventory hn).mpr ⟨k,hk.chord.parallel.order.card.symm.trans hc,rfl⟩
    exact Or.inl ⟨_,mem_filter.mpr ⟨hm,(stats_family hk full).symm.trans he⟩,
      (hk.typeCode_eq full).symm⟩
  exact Or.inr ⟨P,hp,hf,hc,he,rfl⟩

def signedTypes {α : Type*} (g : Finset ℂ → α) (N : ℕ) (p : ℕ × ℕ) : Set α :=
  {t | ∃ P : Finset ℂ, Critical P ∧ P.card=2*N+1 ∧ stats P=p ∧ g P=t}

theorem signedTypes_ncard {α : Type*} (full : Bool) (g : Finset ℂ → α)
    (he : ∀ {P Q : Finset ℂ}, Critical P → Critical Q →
      (g P=g Q ↔ typeCode full P=typeCode full Q)) (hn : 2≤N) (p : ℕ × ℕ) :
    (signedTypes g N p).ncard = familyPart full N p + extraPart full N p := by
  rw [←classified_card full hn p,←Set.ncard_coe_finset]
  symm
  have hs (t : TypeCode) (ht : t ∈ (↑(classified full N p) : Set TypeCode)) :=
    (classified_iff hn).mp ht
  let f (t : TypeCode) (ht : t ∈ (↑(classified full N p) : Set TypeCode)) :=
    g (hs t ht).choose
  apply Set.ncard_congr f
  · intro t ht
    obtain ⟨hp,hc,hu,_⟩ := (hs t ht).choose_spec
    exact ⟨_,hp,hc,hu,rfl⟩
  · intro t u ht hu h
    obtain ⟨hp,_,_,et⟩ := (hs t ht).choose_spec
    obtain ⟨hq,_,_,eu⟩ := (hs u hu).choose_spec
    exact et.symm.trans (((he hp hq).mp h).trans eu)
  rintro _ ⟨P,hp,hc,hu,rfl⟩
  have ht : typeCode full P ∈ (↑(classified full N p) : Set TypeCode) :=
    (classified_iff hn).mpr ⟨P,hp,hc,hu,rfl⟩
  obtain ⟨hq,_,_,eu⟩ := (hs _ ht).choose_spec
  exact ⟨_,ht,(he hq hp).mpr eu⟩

end Symmetry

end Directions.Critical
