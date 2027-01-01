/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyOverlap
public import Odd31.Index.CanonicalFields
public import Odd31.FieldOptimum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A single set of parameters for all affine classes, at every odd size. -/

open Arithmetic ShortAsym
variable {P Q : Finset ℂ} {K : IntermediateField ℚ ℝ}

namespace FamilyKey

theorem polygon_rational {s : ℕ} (hs : 2 ≤ s) :
    Over (⊥ : IntermediateField ℚ ℝ) (insert 0 (roots (2*s))) ↔ s=2 ∨ s=3 := by
  rw [polygon_over hs]
  constructor
  · intro h
    have hl := h.bound
    rw [IntermediateField.finrank_bot,capacity_one] at hl
    omega
  rintro (rfl|rfl)
  · exact ⟨by decide,Complex.I,Complex.isPrimitiveRoot_I,0,by simp,by simp⟩
  exact six_admissible _

end FamilyKey

/-- A finite label 0,...,116, or a normalized parameter of an infinite family. -/
inductive OddKey where
  | family (k : FamilyKey)
  | exception (i : Fin 117)

namespace OddKey

def member (i : Fin 117) : Fin sporadics.length := i.cast sporadics_length.symm
def rep (i : Fin 117) : Finset ℂ := sporadics.get (member i)
theorem rep_mem (i : Fin 117) : rep i ∈ sporadics := List.get_mem _ _

theorem rep_inj : Function.Injective rep := by
  intro i j he
  have h := List.nodup_iff_injective_get.mp sporadics_nodup he
  exact Fin.ext (congrArg Fin.val h)

theorem rep_exists (h : P ∈ sporadics) : ∃ i : Fin 117, rep i = P := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨j.cast sporadics_length,rfl⟩

def model : OddKey → Finset ℂ
  | family k => k.model
  | exception i => rep i

def Realizes (k : OddKey) (P : Finset ℂ) : Prop := ∃ F : PlaneMap, P.image F = k.model

theorem realizes_self (k : OddKey) : k.Realizes k.model :=
  ⟨AffineEquiv.refl ℝ ℂ,image_id⟩

theorem valid (k : OddKey) : Critical k.model := by
  cases k with
  | family k => exact k.model_critical
  | exception i => exact (sporadics_valid (rep_mem i)).1

theorem Realizes.critical {k : OddKey} (hk : k.Realizes P) : Critical P := by
  obtain ⟨F,hF⟩ := hk
  exact critical_of_image hF k.valid

theorem Realizes.avoids {i : Fin 117} (hi : (exception i).Realizes P) : ¬FourFamilies P :=
  (Sporadic.valid ⟨_,rep_mem i,hi⟩).2

theorem Realizes.unique {k l : OddKey} (hk : k.Realizes P) (hl : l.Realizes P) : k=l := by
  cases k with
  | family k =>
    change k.Realizes P at hk
    cases l with
    | family l => exact congrArg family (hk.unique hl)
    | exception i => exact (hl.avoids hk.four).elim
  | exception i =>
    cases l with
    | family l => exact (hk.avoids (FamilyKey.Realizes.four (k:=l) hl)).elim
    | exception j =>
      apply congrArg exception
      apply rep_inj
      exact sporadics_injective (List.mem_toFinset.mpr (rep_mem i))
        (List.mem_toFinset.mpr (rep_mem j)) ((affineClass_eq.mpr hk).symm.trans
          (affineClass_eq.mpr hl))

theorem Realizes.equiv_iff {k l : OddKey} (hk : k.Realizes P) (hl : l.Realizes Q) :
    (∃ F : PlaneMap, P.image F=Q) ↔ k=l := by
  rw [←affineClass_eq]
  have ha := affineClass_eq.mpr hk
  have hb := affineClass_eq.mpr hl
  exact ⟨fun he => hk.unique (affineClass_eq.mp (he.trans hb)),
    fun h => ha.trans (by rw [h,hb])⟩

/-- Positive labels prescribe a square root. Zero denotes the real cubic root h. -/
def labels : List ℕ := Atlas.specs.map Prod.fst ++ [1,5,2,5,5,0,3]

theorem labels_length : labels.length=117 := by
  rw [labels,List.length_append,List.length_map,Atlas.specs_length]
  rfl

def requires (K : IntermediateField ℚ ℝ) (d : ℕ) : Prop :=
  if d=0 then h ∈ K else Real.sqrt d ∈ K

theorem requirements (K : IntermediateField ℚ ℝ) :
    sporadics.map (Over K) = labels.map (requires K) := by
  rw [sporadics,labels,List.map_append,List.map_append,Atlas.catalogue,List.map_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro q hq
    have he : q.1 ≠ 0 := by
      have hd := (Atlas.fieldData hq).1
      intro he
      simp [he] at hd
    exact propext ((Atlas.model_field hq).trans (by simp [requires,he]))
  simp [asymmetric,requires,over0,over1,over2,over3,over4,over5,over6]

def label (i : Fin 117) : ℕ := labels.get (i.cast labels_length.symm)

def definedOver (K : IntermediateField ℚ ℝ) : OddKey → Prop
  | family k => k.definedOver K
  | exception i => requires K (label i)

theorem realizesOver (k : OddKey) : Over K k.model ↔ k.definedOver K := by
  cases k with
  | family k => exact k.model_field
  | exception i =>
    have he := List.getElem_of_eq (requirements K)
      (show i.val < (sporadics.map (Over K)).length by
        rw [List.length_map,sporadics_length];exact i.isLt)
    rw [List.getElem_map,List.getElem_map] at he
    exact Iff.of_eq he

theorem Realizes.field {k : OddKey} (hk : k.Realizes P) :
    HasCoordinates K P ↔ k.definedOver K := by
  rw [←over_iff_coordinates hk.critical.noncol]
  obtain ⟨F,he⟩ := hk
  rw [←over_image_iff F,he,realizesOver]

end OddKey

/-- All odd critical sets have exactly one normalized label. -/
theorem classification_unique : Critical P ↔ ∃! k : OddKey, k.Realizes P := by
  refine ⟨fun h => ?_,fun ⟨_,hk,_⟩ => hk.critical⟩
  rcases odd_classification.mp h with hf|⟨Q,hQ,hF⟩
  · obtain ⟨k,hk⟩ := FamilyKey.of_four hf
    exact ⟨.family k,hk,fun _ hl => hl.unique hk⟩
  obtain ⟨i,rfl⟩ := OddKey.rep_exists hQ
  exact ⟨.exception i,hF,fun _ hl => hl.unique hF⟩

theorem classification_over : Critical P ∧ HasCoordinates K P ↔
    ∃! k : OddKey, k.Realizes P ∧ k.definedOver K := by
  constructor
  · rintro ⟨hp,hc⟩
    obtain ⟨k,hk,_⟩ := classification_unique.mp hp
    exact ⟨k,⟨hk,hk.field.mp hc⟩,fun _ h => h.1.unique hk⟩
  rintro ⟨_,⟨hk,hd⟩,_⟩
  exact ⟨hk.critical,hk.field.mpr hd⟩

end Directions.Critical
