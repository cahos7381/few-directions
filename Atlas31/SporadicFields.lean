/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.SporadicCensus
public import Atlas31.Assembly.AtlasOver
public import Atlas31.Asymmetric.LowOverEnd
public import Directions.Arithmetic.Arithmetic28Models

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Counting affine orbits over an arbitrary real subfield. -/

open Arithmetic ShortAsym

variable {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

theorem over_image_iff (F : PlaneMap) : Over K (P.image F) ↔ Over K P :=
  ⟨fun h => image_affine_symm F P ▸ h.image F.symm,fun h => h.image F⟩

/-- A frame in which *both* coordinates of every point lie in the field. -/
def HasCoordinates (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ F : PlaneMap, ∀ z ∈ P.image F, PointOver K z

theorem HasCoordinates.over (h : HasCoordinates K P) : Over K P := by
  obtain ⟨F,hF⟩ := h
  exact (over_image_iff F).mp (of_coordinates hF)

theorem sporadic_field_iff :
    (Critical P ∧ ¬FourFamilies P) ∧ Over K P ↔
      (∃ q ∈ Atlas.specs, Real.sqrt q.1 ∈ K ∧ ∃ F : PlaneMap, P.image F = Atlas.model q) ∨
      ∃ F : PlaneMap, asymmetricOver K (P.image F) := by
  rw [sporadic_iff]
  constructor
  · rintro ⟨⟨Q,hQ,F,rfl⟩,h⟩
    rcases List.mem_append.mp hQ with hQ|hQ
    · obtain ⟨q,hq,he⟩ := List.mem_map.mp hQ
      exact Or.inl ⟨q,hq,(Atlas.model_field hq).mp (he.symm ▸ h.image F),F,he.symm⟩
    exact Or.inr ⟨F,asymmetricOver_iff.mpr ⟨hQ,h.image F⟩⟩
  rintro (⟨q,hq,hr,F,he⟩|⟨F,hF⟩)
  · refine ⟨⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩),F,he⟩,?_⟩
    exact (over_image_iff F).mp (he.symm ▸ Atlas.model_over hr)
  obtain ⟨hQ,ho⟩ := asymmetricOver_iff.mp hF
  exact ⟨⟨_,List.mem_append_right _ hQ,F,rfl⟩,(over_image_iff F).mp ho⟩

namespace Atlas

def permits (a b c : Bool) (d : ℕ) : Bool :=
  d == 1 || (d == 2 && a) || (d == 3 && b) || (d == 5 && c)

private theorem permits_iff {q : Spec} (hq : q ∈ specs) :
    permits (decide (Real.sqrt 2 ∈ K)) (decide (Real.sqrt 3 ∈ K))
      (decide (Real.sqrt 5 ∈ K)) q.1 = true ↔ Real.sqrt q.1 ∈ K := by
  have hd := (fieldData hq).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with hd|hd|hd|hd <;> simp [permits,hd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem permitted :
    ∀ a b c : Bool, specs.countP (fun q => permits a b c q.1) =
      74 + (if a then 17 else 0) + (if b then 1 else 0) + (if c then 18 else 0) := by
  decide +kernel

theorem catalogue_over_count (K : IntermediateField ℚ ℝ) :
    catalogue.countP (fun P => decide (Over K P)) =
      74 + (if Real.sqrt 2 ∈ K then 17 else 0) + (if Real.sqrt 3 ∈ K then 1 else 0) +
      (if Real.sqrt 5 ∈ K then 18 else 0) := by
  rw [catalogue,List.countP_map]
  have ht := permitted (decide (Real.sqrt 2 ∈ K)) (decide (Real.sqrt 3 ∈ K))
    (decide (Real.sqrt 5 ∈ K))
  simp only [decide_eq_true_eq] at ht
  rw [←ht]
  apply List.countP_congr
  intro q hq
  simp only [Function.comp_apply,decide_eq_true_eq,model_field hq,permits_iff hq]

end Atlas

theorem asymmetric_over_count (K : IntermediateField ℚ ℝ) :
    asymmetric.countP (fun P => decide (Over K P)) =
      1 + (if Real.sqrt 2 ∈ K then 1 else 0) + (if Real.sqrt 3 ∈ K then 1 else 0) +
      (if Real.sqrt 5 ∈ K then 3 else 0) + (if h ∈ K then 1 else 0) := by
  simp only [asymmetric,List.countP_cons,List.countP_nil,decide_eq_true_eq,
    over0,over1,over2,over3,over4,over5,over6,ite_true]
  split_ifs <;> rfl

/-- All real subfields are allowed, with no degree bound. Here h is the
root between 7/5 and 3/2 of X³-X²-1. -/
theorem sporadic_field_count (K : IntermediateField ℚ ℝ) :
    (sporadicClasses (Over K)).ncard =
      75 + (if Real.sqrt 2 ∈ K then 18 else 0) + (if Real.sqrt 3 ∈ K then 2 else 0) +
      (if Real.sqrt 5 ∈ K then 21 else 0) + (if h ∈ K then 1 else 0) := by
  rw [sporadicClasses_count _ (fun P => decide (Over K P))
    (fun _ F hp => hp.image F) (fun _ _ => by simp),←List.countP_eq_length_filter,
    sporadics,List.countP_append,Atlas.catalogue_over_count,asymmetric_over_count]
  split_ifs <;> rfl

theorem sporadic_rational_count :
    (sporadicClasses (Over (⊥ : IntermediateField ℚ ℝ))).ncard = 75 := by
  have hs (p : ℕ) (hp : p.Prime) : Real.sqrt p ∉ (⊥ : IntermediateField ℚ ℝ) :=
    fun hh => hp.irrational_sqrt (IntermediateField.mem_bot.mp hh)
  have h₂ := hs 2 (by decide)
  have h₃ := hs 3 (by decide)
  have h₅ := hs 5 (by decide)
  norm_num at h₂ h₃ h₅
  rw [sporadic_field_count,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₅,ite_eq_right h_notMem_bot]

end Directions.Critical
