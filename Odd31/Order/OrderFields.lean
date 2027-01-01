/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.FullIndex
public import Odd31.Order.OrderCritical

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace FieldCosts

/-! Field of realization for order types under the odd-critical constraint. -/

open OrderTypes OddKey Arithmetic Module

/-- The order type must be realized by a sporadic critical configuration
in the field. Other realizations of the same order type are unrestricted. -/
def types (K : RealField) : Set (Quotient orderSetoid) :=
  {t | ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧ HasCoordinates K P ∧ orderType P=t}

def entries (K : RealField) := sporadics.filter (fun P => decide (Over K P))

theorem entries_sub {K : RealField} {P : Finset ℂ} (hP : P ∈ entries K) :
    P ∈ sporadics ∧ Over K P := by
  simpa [entries] using hP

theorem types_eq (K : RealField) :
    types K = ↑(((entries K).map orderType).toFinset) := by
  ext t
  simp only [types,Set.mem_ofPred_eq,mem_coe,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨P,hp,hf,hK,rfl⟩
    obtain ⟨Q,hQ,F,rfl⟩ := sporadic_iff.mp ⟨hp,hf⟩
    exact ⟨_,List.mem_filter.mpr ⟨hQ,decide_eq_true (hK.over.image F)⟩,orderType_image P F⟩
  rintro ⟨P,hP,rfl⟩
  obtain ⟨hs,hK⟩ := entries_sub hP
  obtain ⟨hp,hf⟩ := sporadics_valid hs
  exact ⟨P,hp,hf,(over_iff_coordinates hp.noncol).mp hK,rfl⟩

def Profile.admits (p : Profile) (d : ℕ) : Bool :=
  if d=0 then p.cubic else Atlas.permits p.two p.three p.five d

theorem field_flags (K : RealField) :
    sporadics.map (fun P => decide (Over K P)) = labels.map (profile K).admits := by
  let d : Prop → Bool := fun p => decide p
  change sporadics.map (d ∘ Over K) = _
  rw [←List.map_map,requirements,List.map_map]
  apply List.map_congr_left
  intro n hn
  rcases List.mem_append.mp hn with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have hs := (Atlas.fieldData hq).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h|h|h|h <;> simp [h,d,Profile.admits,profile,requires,rad,Atlas.permits]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [d,Profile.admits,profile,requires,rad,Atlas.permits]

def selectScores (a : List ℤ) (b : List Bool) : List ℤ :=
  ((a.zip b).filter Prod.snd).map Prod.fst

theorem selectScores_eq {α : Type} (f : α → ℤ) (g : α → Bool) (L : List α) :
    selectScores (L.map f) (L.map g) = (L.filter g).map f := by
  unfold selectScores
  induction L with
  | nil => rfl
  | cons a l ih => cases hg : g a <;> simp [hg,ih]

def Profile.typeScore (p : Profile) : ℕ :=
  75 + (if p.two then 15 else 0) + (if p.three then 2 else 0) +
    (if p.five then 15 else 0) + (if p.two || p.five then 1 else 0) +
    (if p.cubic || p.five then 1 else 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem type_table (p : Profile) :
    (selectScores (tags ++ tailTags) (labels.map p.admits)).toFinset.card = p.typeScore := by
  have he : ∀ a b c d : Bool, (selectScores (tags ++ tailTags)
      (labels.map (Profile.mk a b c d).admits)).toFinset.card =
        (Profile.mk a b c d).typeScore := by decide +kernel
  cases p
  apply he

theorem type_score_eq (K : RealField) : (types K).ncard = (profile K).typeScore := by
  have hd : Distinguished (entries K) :=
    fun _ hp _ hq => sporadics_distinguished _ (entries_sub hp).1 _ (entries_sub hq).1
  have hs : sporadics.map score = tags ++ tailTags := by
    rw [sporadics,List.map_append,catalogue_scores,asymmetric_scores]
  rw [types_eq,Set.ncard_coe_finset,OrderTypes.count hd,entries,←selectScores_eq,hs,
    field_flags,type_table]

end FieldCosts

end Directions.Critical
