/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenCensus
public import Atlas31.SporadicFields

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

open Arithmetic Literal
variable {K : IntermediateField ℚ ℝ}

theorem erase_slopes (hp : Critical P) (ha : a ∈ P) : slopes (P.erase a) = slopes P := by
  apply eq_of_subset_of_card_le
  · exact image_mono _ (offDiag_mono (erase_subset a P))
  rw [card_slopes,card_slopes,card_lines,card_lines,hp.erase_codes ha]

/-- Deleting even an off-centre point retains all realizability fields. -/
theorem erase_over_iff (hp : Critical P) (ha : a ∈ P) :
    Over K (P.erase a) ↔ Over K P := by
  refine ⟨?_,fun h => h.mono (erase_subset _ _)⟩
  rintro ⟨F,hF⟩
  rw [image_erase F.injective,(hp.affine_critical F).erase_slopes
    (mem_image_of_mem F ha)] at hF
  exact ⟨F,hF⟩

theorem even_sporadic_field_count (K : IntermediateField ℚ ℝ) :
    (evenSporadicClasses (Over K)).ncard =
      74 + (if Real.sqrt 2 ∈ K then 17 else 0) + (if Real.sqrt 3 ∈ K then 1 else 0) +
      (if Real.sqrt 5 ∈ K then 18 else 0) := by
  rw [evenSporadicClasses_count _ (fun P => decide (Over K P))
      (fun _ F hp => hp.image F) (fun _ _ => by simp),←List.countP_eq_length_filter,
      evenSporadics,List.countP_map,←Atlas.catalogue_over_count]
  apply List.countP_congr
  intro Q hQ
  have hc := Atlas.catalogue_critical hQ
  have h₀ := (Atlas.catalogue_symmetric hQ).mem_of_odd hc.odd
  simp only [Function.comp_apply,decide_eq_true_eq,hc.erase_over_iff h₀]

theorem even_sporadic_rational_count :
    (evenSporadicClasses (Over (⊥ : IntermediateField ℚ ℝ))).ncard = 74 := by
  have hs (p : ℕ) (hp : p.Prime) : Real.sqrt p ∉ (⊥ : IntermediateField ℚ ℝ) :=
    fun hh => hp.irrational_sqrt (IntermediateField.mem_bot.mp hh)
  have h₂ := hs 2 (by decide)
  have h₃ := hs 3 (by decide)
  have h₅ := hs 5 (by decide)
  norm_num at h₂ h₃ h₅
  rw [even_sporadic_field_count,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₅]

end Directions.Critical
