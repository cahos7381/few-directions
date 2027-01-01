/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenCriterion
public import Odd31.EvenEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

theorem Completion.centre_iff (ha : Completion P a) :
    HasCentre (insert a P) ↔ NearCentre P := by
  rw [near_centre_iff ha.even]
  refine ⟨fun h => ⟨_,ha,h⟩,?_⟩
  rintro ⟨b,hb,h⟩
  rwa [completion_unique_all ha hb]

theorem near_centre_exclusive (hp : EvenCritical P) (hs : HasCentre P)
    (hx : x ∈ P) : ¬ HasCentre (P.erase x) := by
  obtain ⟨u,hu⟩ := hs
  rintro ⟨o,ho⟩
  obtain ⟨ha,hc⟩ := core_completion hp hx ho
  have he := completion_unique_all (SymmetricAt.completion hu hp) ha
  have hs' := SymmetricAt.insert hu
  rw [he] at hs'
  have he' := hs'.unique hc (insert_nonempty _ _)
  have hx' : o=x := by linear_combination he'
  exact ha.1 (by rw [hx',add_sub_cancel_right];exact hx)

theorem near_centre_unique (hp : EvenCritical P) (hx : x ∈ P) (hy : y ∈ P)
    (hs : HasCentre (P.erase x)) (ht : HasCentre (P.erase y)) : x=y := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  obtain ⟨ha,hc⟩ := core_completion hp hx hu
  obtain ⟨hb,hd⟩ := core_completion hp hy hv
  have he := completion_unique_all ha hb
  rw [he] at hc
  have h := hc.unique hd (insert_nonempty _ _)
  rw [h] at he
  exact sub_right_inj.mp he

def ExceptionalDeletion (P : Finset ℂ) : Prop :=
  ∃ Q ∈ asymmetric, ∃ x ∈ Q, ∃ F : PlaneMap, P.image F=Q.erase x

theorem exceptional_deletion_iff :
    ExceptionalDeletion P ↔ (∃ a, Completion P a) ∧ ¬ NearCentre P := by
  constructor
  · rintro ⟨Q,hQ,x,hx,F,hF⟩
    have he : (insert (F.symm x) P).image F = Q := by
      rw [image_insert,F.apply_symm_apply,hF,insert_erase hx]
    have hh := asymmetric_property hQ
    have ha : Completion P (F.symm x) := by
      refine ⟨?_,critical_of_image he hh.1⟩
      intro hy
      have hu := mem_image_of_mem F hy
      rw [hF,F.apply_symm_apply] at hu
      exact notMem_erase _ _ hu
    exact ⟨⟨_,ha⟩,fun h => AsymmetricModels.no_center ⟨Q,hQ,F,he⟩ (ha.centre_iff.mpr h)⟩
  rintro ⟨⟨a,ha⟩,hn⟩
  have hs : ¬ HasCentre (insert a P) := fun h => hn (ha.centre_iff.mp h)
  obtain ⟨Q,hQ,F,hF⟩ := sporadic_iff.mp ⟨ha.2,fun hf => hs hf.centre⟩
  rcases List.mem_append.mp hQ with hQ|hQ
  · exact (hs (HasCentre.pull F (by rw [hF];exact Atlas.catalogue_centre hQ))).elim
  have hx : F a ∈ Q := hF ▸ mem_image_of_mem F (mem_insert_self a P)
  exact ⟨Q,hQ,F a,hx,F,by rw [←hF,←image_erase F.injective,erase_insert ha.1]⟩

theorem all_completable_iff (hp : EvenCritical P) :
    (∃ a, Completion P a) ↔ NearCentre P ∨ ExceptionalDeletion P := by
  rw [exceptional_deletion_iff]
  by_cases hn : NearCentre P
  · obtain ⟨a,ha,_⟩ := (near_centre_iff hp).mp hn
    exact iff_of_true ⟨a,ha⟩ (Or.inl hn)
  simp [hn]

theorem exceptional_deletion_classes :
    {A | ∃ P, ExceptionalDeletion P ∧ affineClass P=A} = puncturedClasses (fun Q => ¬HasCentre Q) := by
  ext A
  constructor
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨⟨a,ha⟩,hn⟩ := exceptional_deletion_iff.mp hP
    have hs : ¬HasCentre (insert a P) := fun h => hn (ha.centre_iff.mp h)
    exact ⟨P,a,ha,fun hf => hs hf.centre,hs,rfl⟩
  rintro ⟨P,a,ha,_,hs,rfl⟩
  exact ⟨P,exceptional_deletion_iff.mpr ⟨⟨a,ha⟩,fun h => hs (ha.centre_iff.mpr h)⟩,rfl⟩

private theorem final_sum (p : Finset ℂ → Prop)
    (hp : ∀ Q ∈ Atlas.catalogue, ¬ p Q) (hq : ∀ Q ∈ asymmetric, p Q) :
    (sporadics.map (fun Q => if p Q then orbitCount Q else 0)).sum = 33 := by
  rw [sporadics,List.map_append,List.sum_append]
  let f := fun Q => if p Q then orbitCount Q else 0
  have ha : Atlas.catalogue.map f = Atlas.catalogue.map (fun _ => 0) := by
    apply List.map_congr_left
    intro Q hQ
    exact ite_eq_right (hp _ hQ)
  have hb : asymmetric.map f = asymmetric.map orbitCount := by
    apply List.map_congr_left
    intro Q hQ
    exact ite_eq_left (hq _ hQ)
  rw [ha,hb,asymmetric_orbitCounts]
  simp

theorem exceptional_deletion_count :
    {A | ∃ P, ExceptionalDeletion P ∧ affineClass P=A}.ncard = 33 := by
  rw [exceptional_deletion_classes,puncturedClasses_count _
    (fun _ F h hh => h (HasCentre.pull F hh))]
  exact final_sum _ (fun _ h => not_not.mpr (Atlas.catalogue_centre h))
    (fun _ h => (asymmetric_property h).2)


end Directions.Critical
