/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropPhase

/-!
# The occupied cosets are consecutive powers of one rotation
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona
open scoped Pointwise
variable {t q p : ℕ} {P : Finset ℂ} {x y a g w : ℂ}
  {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K] {F : PlaneMap}


open Turn.Petals

theorem Full.common (h : Full P K q t F) (hp : Over K P) (hq : 2 ≤ q) :
    Common (P.image F) t := by
  have ht := h.large
  refine ⟨h.unit,by omega,by rwa [h.width hp],h.small hq,
    fun s _ => h.orbit hp s,?_⟩
  intro s hs r hr _
  rw [h.cell_size hp hs,h.cell_size hp hr]
  omega

/-- The start and the next vertex are actual points in the transformed set. -/
theorem Full.stack (h : Full P K q t F) (hp : Over K P) (hq : 2 ≤ q) :
    ∃ a g : ℂ, Track (P.image F) a g ∧ Corona.Frame a g t q ∧
      P.image F = Corona.stack a g t q ∧ ∀ w : ℂ, IsPrimitiveRoot w t → g ∈ cyclo w := by
  have hc := h.common hp hq
  obtain ⟨a,g,ho⟩ := hc.track
  have hf := ho.frame hc
  have he := ho.containment hc
  rw [h.width hp] at hf he
  refine ⟨a,g,ho,hf,eq_of_subset_of_card_le he ?_,?_⟩
  · rw [hf.stack_card,card_image_of_injective _ F.injective,h.size]
  intro w hw
  have hj := h.ratio_mem hp ho.next ho.start hw
  rwa [mul_comm a,mul_div_cancel_right₀ _ (unit_ne hf.anchor)] at hj

theorem substack (h : p ≤ q) : Corona.stack a g t p ⊆ Corona.stack a g t q := by
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_stack.mp hx
  exact mem_stack.mpr ⟨i,hi.trans_le h,he⟩

end Directions.BandGap.Lift.Drop
