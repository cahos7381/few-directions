/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenMarked

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- The affine classes of marked odd critical configurations. -/
def allMarkedClasses : Set (Set (Finset ℂ × ℂ)) :=
  {A | ∃ P : Finset ℂ, Critical P ∧ ∃ a ∈ P, markedClass P a=A}

/-- The affine classes of even sets with a critical completion. -/
def allCompletableClasses : Set (Set (Finset ℂ)) :=
  {A | ∃ P : Finset ℂ, (∃ a, Completion P a) ∧ affineClass P=A}

/-- Erasure on the level of affine classes. -/
def deleteMark (A : Set (Finset ℂ × ℂ)) : Set (Finset ℂ) :=
  (fun u : Finset ℂ × ℂ => u.1.erase u.2) '' A

theorem deleteMark_class (P : Finset ℂ) (a : ℂ) :
    deleteMark (markedClass P a) = affineClass (P.erase a) := by
  ext Q
  constructor
  · rintro ⟨⟨R,b⟩,⟨F,hF,hb⟩,rfl⟩
    change P.image F=R at hF
    change F a=b at hb
    exact ⟨F,by rw [image_erase F.injective,hF,hb]⟩
  rintro ⟨F,rfl⟩
  exact ⟨(P.image F,F a),⟨F,rfl,rfl⟩,(image_erase F.injective P a).symm⟩

theorem deleteMark_bijective : Set.BijOn deleteMark allMarkedClasses allCompletableClasses := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨P,hp,a,ha,rfl⟩
    exact ⟨P.erase a,⟨a,hp.completion_erase ha⟩,(deleteMark_class _ _).symm⟩
  · rintro _ ⟨P,hp,a,ha,rfl⟩ _ ⟨Q,hq,b,hb,rfl⟩ he
    rw [deleteMark_class,deleteMark_class] at he
    exact (markedClass_iff_erase hp hq ha hb).mpr he
  rintro _ ⟨P,⟨a,ha⟩,rfl⟩
  refine ⟨_,⟨_,ha.2,a,mem_insert_self _ _,rfl⟩,?_⟩
  rw [deleteMark_class,erase_insert ha.1]

set_option maxRecDepth 8192 in
theorem puncturedClasses_finset (p : Finset ℂ → Prop)
    (hinv : ∀ P (F : PlaneMap), p P → p (P.image F)) :
    (puncturedClasses p).ncard = ∑ Q ∈ sporadics.toFinset, if p Q then orbitCount Q else 0 := by
  rw [puncturedClasses_eq p hinv,Set.ncard_coe_finset,card_biUnion,←sum_filter]
  · apply sum_congr rfl
    intro Q hQ
    exact punctures_card (sporadics_valid (List.mem_toFinset.mp (mem_filter.mp hQ).1)).1
  intro X hX Y hY hn
  exact punctures_disjoint (mem_filter.mp hX).1 (mem_filter.mp hY).1 hn

private theorem sum_nodup (S : List (Finset ℂ)) (hs : S.Nodup) (f : Finset ℂ → ℕ) :
    ∑ Q ∈ S.toFinset, f Q = (S.map f).sum := by
  induction S with
  | nil => simp
  | cons Q S ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hs
    rw [List.toFinset_cons,sum_insert (by simpa using hn),List.map_cons,List.sum_cons,ih hs]

theorem puncturedClasses_count (p : Finset ℂ → Prop)
    (hinv : ∀ P (F : PlaneMap), p P → p (P.image F)) :
    (puncturedClasses p).ncard = (sporadics.map (fun Q => if p Q then orbitCount Q else 0)).sum := by
  rw [puncturedClasses_finset p hinv,sum_nodup _ sporadics_nodup]

theorem puncturedClasses_total :
    (puncturedClasses (fun _ => True)).ncard = (sporadics.map orbitCount).sum := by
  simpa only [ite_true] using puncturedClasses_count (fun _ => True) (fun _ _ _ => trivial)

set_option maxRecDepth 8192 in
theorem puncturedCensus_count (n : ℕ) :
    (puncturedClasses (fun Q => Q.card=n+1)).ncard = puncturedCensus n :=
  by
    rw [puncturedClasses_finset _ (fun _ F h => by rw [card_image_of_injective _ F.injective,h])]
    unfold puncturedCensus
    apply sum_congr rfl
    intro Q _
    split_ifs <;> rfl

end Directions.Critical
