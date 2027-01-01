/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenOrbit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- Marked odd critical configurations. -/
def MarkedOdd := {u : Finset ℂ × ℂ // Critical u.1 ∧ u.2 ∈ u.1}

/-- Even configurations admitting a new point with no new direction.
The completion point does not form part of the data. -/
def CompletableEven := {P : Finset ℂ // ∃ a, Completion P a}

/-- Deleting the mark is a bijection even before taking affine classes. -/
def markedEquiv : MarkedOdd ≃ CompletableEven where
  toFun X := ⟨X.val.1.erase X.val.2,X.val.2,X.property.1.completion_erase X.property.2⟩
  invFun Y := ⟨(insert Y.property.choose Y.val,Y.property.choose),Y.property.choose_spec.2,
    mem_insert_self _ _⟩
  left_inv X := by
    let Y : CompletableEven := ⟨X.val.1.erase X.val.2,
      X.val.2,X.property.1.completion_erase X.property.2⟩
    have ha : Y.property.choose = X.val.2 :=
      completion_unique_all Y.property.choose_spec (X.property.1.completion_erase X.property.2)
    apply Subtype.ext
    change (insert Y.property.choose (X.val.1.erase X.val.2),Y.property.choose) = _
    rw [ha,insert_erase X.property.2]
  right_inv Y := Subtype.ext (erase_insert Y.property.choose_spec.1)

def markedClass (P : Finset ℂ) (a : ℂ) : Set (Finset ℂ × ℂ) :=
  {u | ∃ F : PlaneMap, P.image F=u.1 ∧ F a=u.2}

theorem markedClass_eq :
    markedClass P a = markedClass Q b ↔ ∃ F : PlaneMap, P.image F=Q ∧ F a=b := by
  constructor
  · intro he
    have h : (Q,b) ∈ markedClass Q b := ⟨AffineEquiv.refl ℝ ℂ,image_id,rfl⟩
    rw [←he] at h
    exact h
  rintro ⟨F,hF,rfl⟩
  ext u
  constructor
  · rintro ⟨G,hG,hz⟩
    refine ⟨F.symm.trans G,?_,by simpa using hz⟩
    change Q.image (G ∘ F.symm) = _
    rw [←image_image,←hF,image_affine_symm,hG]
  rintro ⟨G,hG,hz⟩
  refine ⟨F.trans G,?_,hz⟩
  change P.image (G ∘ F) = _
  rw [←image_image,hF,hG]

theorem markedClass_iff_erase (hp : Critical P) (hq : Critical Q) (ha : a ∈ P) (hb : b ∈ Q) :
    markedClass P a = markedClass Q b ↔ affineClass (P.erase a) = affineClass (Q.erase b) := by
  rw [affineClass_eq,markedClass_eq]
  exact exists_congr fun F => (erase_image_iff hp hq ha hb F).symm

/-- The even sporadic deletion classes. The predicate is tested on
the unique odd completion. -/
def puncturedClasses (p : Finset ℂ → Prop := fun _ => True) : Set (Set (Finset ℂ)) :=
  {A | ∃ P : Finset ℂ, ∃ a, Completion P a ∧ ¬FourFamilies (insert a P) ∧
    p (insert a P) ∧ affineClass P=A}

theorem mem_punctures (ha : a ∈ P) :
    affineClass (P.erase a) ∈ punctures P := by
  exact mem_image_of_mem (fun x => affineClass (P.erase x)) ha

theorem punctures_disjoint : (↑sporadics.toFinset : Set (Finset ℂ)).PairwiseDisjoint punctures := by
  intro P hP Q hQ hn
  apply Finset.disjoint_left.mpr
  intro X h₁ h₂
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
  obtain ⟨y,hy,he⟩ := mem_image.mp h₂
  obtain ⟨F,hF⟩ := affineClass_eq.mp he.symm
  have hp := (sporadics_valid (List.mem_toFinset.mp hP)).1
  have hq := (sporadics_valid (List.mem_toFinset.mp hQ)).1
  have hf := ((erase_image_iff hp hq hx hy F).mp hF).1
  exact hn (sporadics_injective hP hQ (affineClass_eq.mpr ⟨F,hf⟩))

theorem puncturedClasses_eq (p : Finset ℂ → Prop)
    (hinv : ∀ P (F : PlaneMap), p P → p (P.image F)) :
    puncturedClasses p = ↑((sporadics.toFinset.filter p).biUnion punctures) := by
  ext A
  simp only [puncturedClasses,Set.mem_ofPred_eq,mem_coe,mem_biUnion,mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨P,a,ha,hf,hp,rfl⟩
    obtain ⟨Q,hQ,F,hF⟩ := sporadic_iff.mp ⟨ha.2,hf⟩
    refine ⟨Q,⟨hQ,hF ▸ hinv _ F hp⟩,?_⟩
    have hx : F a ∈ Q := hF ▸ mem_image_of_mem F (mem_insert_self a P)
    have he : P.image F = Q.erase (F a) := by
      rw [←hF,←image_erase F.injective,erase_insert ha.1]
    rw [←affineClass_image P F,he]
    exact mem_punctures hx
  rintro ⟨Q,⟨hQ,hp⟩,hA⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
  obtain ⟨hc,hf⟩ := sporadics_valid hQ
  exact ⟨Q.erase a,a,hc.completion_erase ha,by rwa [insert_erase ha],
    by rwa [insert_erase ha],rfl⟩

end Directions.Critical
