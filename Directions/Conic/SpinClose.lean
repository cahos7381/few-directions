module

public import Directions.Conic.SpinFour

/-!
# Antipodal completion covers the entire difference group
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

theorem SmallHoles.escape (h : SmallHoles A s t) (hr : rim A s t ∪ rim A t s=owners A)
    (hx : u∈rim A s t) : -u∉rim A s t := by
  have ht {a} (ha : a∈defect A t) : -a∈A :=
    owners_sub (h.twin (hr ▸ mem_union_right (rim A s t)
      (show a∈rim A t s from mem_union_left _ ha)))
  intro hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact neg_diff _ (card_le_one.mp h.fst _ hy _ hx)
  · have he := ht (mem_filter.mp hy).2
    rw [div_neg,neg_neg] at he
    exact (mem_filter.mp hx).2 he
  · exact (mem_filter.mp hy).2 (by rw [div_neg];exact ht (mem_filter.mp hx).2)
  have he := card_le_one.mp h.snd _ (mem_filter.mp hy).2 _ (mem_filter.mp hx).2
  exact neg_diff _ (div_right_injective he)

theorem SmallHoles.reach (h : SmallHoles A s t) (hr : rim A s t ∪ rim A t s=owners A)
    (hx : u∈A) : t/s*u∈A ∨ -(t/s*u)∈A := by
  by_cases he : u∈rim A s t
  · have hu : u∈owners A := by rw [←hr];exact mem_union_left _ he
    have ht := advance (owners_sub (h.twin hu)) (h.escape hr he)
    exact .inr (by rwa [mul_neg] at ht)
  exact .inl (advance hx he)

theorem SmallHoles.close (h : SmallHoles A s t) (ha : 1∈A) (hf : Drift A s t)
    (hr : rim A s t ∪ rim A t s=owners A) : A/A⊆ A ∪ A.image (-·) := by
  have he := h.track.sweep hf (R:=fun u => u∈A ∨ -u∈A) (.inl ha) (by
    intro u hu
    rcases hu with hu|hu
    · exact h.reach hr hu
    have hl := h.reach hr hu
    rwa [mul_neg,neg_neg,or_comm] at hl)
  intro x hx
  rcases he x hx with hu|hu
  · exact mem_union_left _ hu
  exact mem_union_right _ (mem_image.mpr ⟨_,hu,neg_neg _⟩)

end Turn

end Directions
