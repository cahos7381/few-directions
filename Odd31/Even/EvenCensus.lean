/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenAtlas

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- Even symmetric sporadic affine classes satisfying a given condition. -/
def evenSporadicClasses (p : Finset ℂ → Prop := fun _ => True) : Set (Set (Finset ℂ)) :=
  {A | ∃ P : Finset ℂ, EvenCritical P ∧ HasCentre P ∧ ¬EvenFamilies P ∧ p P ∧ affineClass P=A}

theorem evenSporadicClasses_eq (p : Finset ℂ → Prop) (b : Finset ℂ → Bool)
    (hinv : ∀ P (F : PlaneMap), p P → p (P.image F))
    (hb : ∀ P ∈ evenSporadics, b P = true ↔ p P) :
    evenSporadicClasses p = ↑((evenSporadics.filter b).toFinset.image affineClass) := by
  ext A
  simp only [evenSporadicClasses,Set.mem_ofPred_eq,mem_coe,mem_image,List.mem_toFinset,List.mem_filter]
  constructor
  · rintro ⟨P,h,hs,hf,hp,rfl⟩
    obtain ⟨Q,hQ,F,rfl⟩ := even_sporadic_iff.mp ⟨h,hs,hf⟩
    exact ⟨_,⟨hQ,(hb _ hQ).mpr (hinv P F hp)⟩,affineClass_image P F⟩
  rintro ⟨P,⟨hP,hbP⟩,rfl⟩
  obtain ⟨hc,hs,hf⟩ := evenSporadics_valid hP
  exact ⟨P,hc,⟨0,hs⟩,hf,(hb _ hP).mp hbP,rfl⟩

theorem evenSporadicClasses_count (p : Finset ℂ → Prop) (b : Finset ℂ → Bool)
    (hinv : ∀ P (F : PlaneMap), p P → p (P.image F))
    (hb : ∀ P ∈ evenSporadics, b P = true ↔ p P) :
    (evenSporadicClasses p).ncard = (evenSporadics.filter b).length := by
  rw [evenSporadicClasses_eq p b hinv hb,Set.ncard_coe_finset,card_image_of_injOn,
    List.toFinset_card_of_nodup (evenSporadics_nodup.filter b)]
  exact evenSporadics_injective.mono fun _ hx => List.mem_toFinset.mpr
    (List.mem_filter.mp (List.mem_toFinset.mp hx)).1

theorem even_sporadic_count :
    {A | ∃ P : Finset ℂ, EvenCritical P ∧ HasCentre P ∧ ¬EvenFamilies P ∧
      affineClass P=A}.ncard = 110 := by
  have h := evenSporadicClasses_count (fun _ => True) (fun _ => true)
    (fun _ _ _ => trivial) (fun _ _ => by simp)
  simpa [evenSporadicClasses,evenSporadics_length] using h

/-- Shift the odd census down by one, removing the seven asymmetric classes. -/
def evenCensus (n : ℕ) :=
  census (n+1) - [7,7,9,11,13,13,13].count (n+1)

theorem evenSporadics_sizes (n : ℕ) :
    (evenSporadics.map card).count n = evenCensus n := by
  have he : (evenSporadics.map card).map Nat.succ = Atlas.catalogue.map card := by
    rw [evenSporadics,List.map_map,List.map_map]
    apply List.map_congr_left
    intro Q hQ
    exact card_erase_add_one ((Atlas.catalogue_symmetric hQ).mem_of_odd
      (Atlas.catalogue_critical hQ).odd)
  rw [←List.count_map_of_injective _ Nat.succ Nat.succ_injective n,he,
    evenCensus,←sporadics_sizes,sporadics,List.map_append,List.count_append,
    asymmetric_sizes,Nat.add_sub_cancel]

theorem even_sporadic_census (n : ℕ) :
    (evenSporadicClasses (fun P => P.card=n)).ncard = evenCensus n := by
  rw [evenSporadicClasses_count _ (fun P => P.card == n)
      (fun _ F h => by rw [card_image_of_injective _ F.injective,h])
      (fun _ _ => beq_iff_eq),←evenSporadics_sizes,List.count_eq_length_filter,
      List.filter_map,List.length_map]
  rfl

end Directions.Critical
