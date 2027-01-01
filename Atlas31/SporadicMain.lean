/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Assembly.SporadicCover
public import Atlas31.Singleton.SingleMiniEnd
public import Critical31.SharpFour

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The complete classification of odd direction-critical sets. -/

open Literal
variable {P Q : Finset ℂ}

theorem short_singles : ShortSingles :=
  fun C h hs _ ht hd hf => C.single_listed h hs ht hd hf

/-- Each sporadic class has a representative on the list, and conversely. -/
theorem sporadic_iff : (Critical P ∧ ¬FourFamilies P) ↔ Sporadic P :=
  sporadic_of_short_singles short_singles

/-- The classification has no lower bound on the number of points. -/
theorem odd_classification : Critical P ↔ FourFamilies P ∨ Sporadic P := by
  constructor
  · intro hp
    by_cases h : FourFamilies P
    · exact Or.inl h
    exact Or.inr (sporadic_iff.mp ⟨hp,h⟩)
  rintro (h|h)
  · exact polygon_or_linear_critical h.symm
  exact h.valid.1

/-- Ordinary slopes with one extra label for the vertical direction. -/
theorem odd_by_slopes (ho : Odd P.card) (hp : ¬Collinear ℝ (P : Set ℂ)) :
    (slopes P).card = P.card - 1 ↔
      PolygonWithCenter P ∨ Bipencil P ∨ ExponentialCross P ∨ Tricolumnar P ∨
      ∃ Q ∈ sporadics, ∃ F : PlaneMap, P.image F = Q := by
  rw [card_slopes]
  have e : (lines P).card = P.card - 1 ↔ Critical P := by
    refine ⟨fun he => ⟨hp,ho,he.le⟩,fun h => ?_⟩
    have := h.count_add_one
    omega
  rw [e,odd_classification,FourFamilies,LinearFamilies,Sporadic]
  tauto

/-- The affine orbit of a finite real plane configuration. -/
def affineClass (P : Finset ℂ) : Set (Finset ℂ) := {Q | ∃ F : PlaneMap, P.image F = Q}

theorem affineClass_self (P : Finset ℂ) : P ∈ affineClass P :=
  ⟨AffineEquiv.refl ℝ ℂ,image_id⟩

theorem affineClass_image (P : Finset ℂ) (F : PlaneMap) :
    affineClass (P.image F) = affineClass P := by
  ext Q
  constructor
  · rintro ⟨G,he⟩
    exact ⟨F.trans G,by rw [image_image] at he;exact he⟩
  rintro ⟨G,rfl⟩
  refine ⟨F.symm.trans G,?_⟩
  rw [image_image]
  exact image_congr fun x _ => by simp

theorem affineClass_eq : affineClass P = affineClass Q ↔ ∃ F : PlaneMap, P.image F = Q := by
  refine ⟨fun h => show Q ∈ affineClass P by rw [h];exact affineClass_self Q,?_⟩
  rintro ⟨F,rfl⟩
  exact (affineClass_image P F).symm

theorem sporadics_injective : Set.InjOn affineClass (↑sporadics.toFinset : Set (Finset ℂ)) := by
  intro X hX Y hY h
  obtain ⟨i,hi,hx⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hX)
  obtain ⟨j,hj,hy⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hY)
  rcases lt_trichotomy i j with h'|h'|h'
  · obtain ⟨F,he⟩ := affineClass_eq.mp h
    exact (List.pairwise_iff_getElem.mp sporadics_pairwise i j hi hj h' F (by rwa [hx,hy])).elim
  · subst j;exact hx.symm.trans hy
  obtain ⟨F,he⟩ := affineClass_eq.mp h.symm
  exact (List.pairwise_iff_getElem.mp sporadics_pairwise j i hj hi h' F (by rwa [hx,hy])).elim

/-- The list is a transversal. Uniqueness refers to the configuration,
not to the choice of an affine map. -/
theorem unique_sporadic (h : Critical P) (hf : ¬FourFamilies P) :
    ∃! Q, Q ∈ sporadics ∧ ∃ F : PlaneMap, P.image F = Q := by
  obtain ⟨Q,hQ,hF⟩ := sporadic_iff.mp ⟨h,hf⟩
  refine ⟨Q,⟨hQ,hF⟩,?_⟩
  intro R hR
  exact sporadics_injective (List.mem_toFinset.mpr hR.1) (List.mem_toFinset.mpr hQ)
    ((affineClass_eq.mpr hR.2).symm.trans (affineClass_eq.mpr hF))

/-- Sporadic affine classes, optionally restricted by an invariant condition. -/
def sporadicClasses (p : Finset ℂ → Prop := fun _ => True) : Set (Set (Finset ℂ)) :=
  {A | ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧ p P ∧ affineClass P=A}

theorem sporadicClasses_eq (p : Finset ℂ → Prop) (b : Finset ℂ → Bool)
    (hinv : ∀ P (F : PlaneMap), p P → p (P.image F))
    (hb : ∀ P ∈ sporadics, b P = true ↔ p P) :
    sporadicClasses p = ↑((sporadics.filter b).toFinset.image affineClass) := by
  ext A
  simp only [sporadicClasses,Set.mem_ofPred_eq,mem_coe,mem_image,List.mem_toFinset,List.mem_filter]
  constructor
  · rintro ⟨P,h,hf,hp,rfl⟩
    obtain ⟨Q,hQ,F,rfl⟩ := sporadic_iff.mp ⟨h,hf⟩
    exact ⟨_,⟨hQ,(hb _ hQ).mpr (hinv P F hp)⟩,affineClass_image P F⟩
  rintro ⟨P,⟨hP,hbP⟩,rfl⟩
  exact ⟨P,(sporadics_valid hP).1,(sporadics_valid hP).2,(hb _ hP).mp hbP,rfl⟩

theorem sporadicClasses_count (p : Finset ℂ → Prop) (b : Finset ℂ → Bool)
    (hinv : ∀ P (F : PlaneMap), p P → p (P.image F))
    (hb : ∀ P ∈ sporadics, b P = true ↔ p P) :
    (sporadicClasses p).ncard = (sporadics.filter b).length := by
  rw [sporadicClasses_eq p b hinv hb,Set.ncard_coe_finset,card_image_of_injOn,
    List.toFinset_card_of_nodup (sporadics_nodup.filter b)]
  exact sporadics_injective.mono fun _ hx => List.mem_toFinset.mpr
    (List.mem_filter.mp (List.mem_toFinset.mp hx)).1

/-- The number of distinct affine classes outside all four infinite families. -/
theorem sporadic_count :
    {A | ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧ affineClass P=A}.ncard = 117 := by
  have h := sporadicClasses_count (fun _ => True) (fun _ => true)
    (fun _ _ _ => trivial) (fun _ _ => by simp)
  simpa [sporadicClasses,sporadics_length] using h

end Directions.Critical
