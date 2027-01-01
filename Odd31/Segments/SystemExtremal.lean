/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemBounds

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Equality cases and their numbers of affine equivalence classes. -/

namespace System

open Atlas

variable {P : Finset ℂ}

private theorem two_le (h : Critical P) : 2 ≤ P.card := by
  by_contra! hn
  obtain ⟨k,hk⟩ := h.odd
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show P.card = 1 by omega)
  apply h.noncol
  simpa using collinear_singleton ℝ x

theorem optimum_full_iff (h : Critical P) :
    Optimal P (P.card-1) ↔ HasCompleteSystem P :=
  ⟨fun ho => ho.1.full h.count,fun hc => by rw [←h.exact_count];exact optimal_full hc⟩

theorem optimum_one_iff (h : Critical P) :
    Optimal P (P.card-2) ↔ OneMiss P := by
  refine ⟨fun hh => ?_,fun ho => ho.info.2.2⟩
  rcases trichotomy h with ⟨_,ha⟩|⟨ho,_⟩|⟨ht,ht'⟩
  · have := hh.unique ha
    have := two_le h
    omega
  · exact ho
  have := hh.unique ht'
  have := ht.info.2.1
  omega

theorem optimum_two_iff (h : Critical P) :
    Optimal P (P.card-3) ↔ TwoMiss P := by
  refine ⟨fun hh => ?_,fun ht => by rw [ht.info.2.1];exact ht.info.2.2⟩
  rcases trichotomy h with ⟨_,ha⟩|⟨ho,ho'⟩|⟨ht,_⟩
  · have := hh.unique ha
    have := two_le h
    omega
  · have := hh.unique ho'
    have := ho.info.2.1
    omega
  exact ht

/-- Maximum cardinality exactly $n-2$. -/
theorem one_miss_count :
    {A | ∃ P : Finset ℂ, Critical P ∧ Optimal P (P.card-2) ∧ affineClass P = A}.ncard = 3 := by
  let L := [atIndex 13,atIndex 41,atIndex 89]
  have hl : L.Sublist systemObstructions :=
    List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
  have he : {A | ∃ P : Finset ℂ, Critical P ∧ Optimal P (P.card-2) ∧ affineClass P=A} =
      ↑(L.toFinset.image affineClass) := by
    ext A
    simp only [Set.mem_ofPred_eq,mem_coe,mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨P,h,hp,rfl⟩
      obtain ⟨Q,hQ,hF⟩ := (optimum_one_iff h).mp hp
      exact ⟨_,hQ,hF.symm⟩
    rintro ⟨P,hP,rfl⟩
    exact ⟨P,(obstruction_valid (hl.subset hP)).1,(OneMiss.info ⟨P,hP,rfl⟩).2.2,rfl⟩
  rw [he,Set.ncard_coe_finset,card_image_of_injOn,
    List.toFinset_card_of_nodup (obstruction_nodup.sublist hl)]
  · rfl
  exact sporadics_injective.mono fun _ hx =>
    List.mem_toFinset.mpr (obstruction_sporadic (hl.subset (List.mem_toFinset.mp hx)))

/-- Maximum cardinality exactly $n-3$. -/
theorem two_miss_classes :
    {A | ∃ P : Finset ℂ, Critical P ∧ Optimal P (P.card-3) ∧ affineClass P=A} =
      {affineClass (atIndex 23)} := by
  ext A
  constructor
  · rintro ⟨P,h,hp,rfl⟩
    exact (optimum_two_iff h).mp hp
  intro hm
  rw [Set.mem_singleton_iff] at hm
  exact ⟨_,info23.1,(optimum_two_iff info23.1).mpr rfl,hm.symm⟩

theorem two_miss_count :
    {A | ∃ P : Finset ℂ, Critical P ∧ Optimal P (P.card-3) ∧ affineClass P=A}.ncard = 1 := by
  rw [two_miss_classes,Set.ncard_singleton]

end System


end Directions.Critical
