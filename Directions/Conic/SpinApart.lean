module

public import Directions.Conic.SpinReverse

/-!
# Completeness when the two holes are not antipodes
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

theorem Unbalanced.complete (h : Unbalanced A s t) (ha : 1∈A) (hf : Drift A s t) :
    A*A=restricted A := by
  refine Subset.antisymm ?_ (restricted_subset _)
  intro z hz
  by_contra hn
  have hm : (missing A).Nonempty := ⟨z,mem_sdiff.mpr ⟨hz,hn⟩⟩
  have hc := h.base.four hm
  have he := card_le_card (owners_sub (X:=A))
  have hr := h.rims (h.track.turn ha hf (by omega)) hm
  have heach {x : ℂˣ} (hx : x∈A) : t/s*x∈A ∨ -(t/s*x)∈A := by
    by_cases hd : x∈defect A s
    · have hy : x∈owners A := by
        rw [←hr]
        exact mem_union_left _ (mem_union_left _ hd)
      have hv := outside (owners_sub (h.base.twin hy)) (h.free _ hd)
      have hu := always h.snd hv
      rw [div_div_eq_mul_div,←div_mul_eq_mul_div,mul_neg] at hu
      exact .inr hu
    left
    rw [div_mul_eq_mul_div,←div_div_eq_mul_div]
    exact always h.snd (outside hx hd)
  have hs := h.track.sweep hf (R:=fun u => u∈A ∨ -u∈A) (.inl ha) (by
    intro u hu
    rcases hu with hu|hu
    · exact heach hu
    have hl := heach hu
    rwa [mul_neg,neg_neg,or_comm] at hl)
  have hu : (A/A).card≤(A ∪ A.image (-·)).card := by
    apply card_le_card
    intro x hx
    rcases hs x hx with hh|hh
    · exact mem_union_left _ hh
    exact mem_union_right _ (mem_image.mpr ⟨_,hh,neg_neg _⟩)
  have ht : owners A⊆ A ∩ A.image (-·) :=
    fun x hx => mem_inter.mpr ⟨owners_sub hx,mem_image.mpr ⟨_,owners_sub (h.base.twin hx),neg_neg x⟩⟩
  have hv := card_le_card ht
  have h₀ := card_union_add_card_inter A (A.image (-·))
  have hh := card_image_le (s:=A) (f:=(-·))
  have hg := h.track.group ha hf
  have hsub : A⊆A/A := fun v hv => by simpa using div_mem_div hv ha
  have h₁ : A*A⊆A/A := by
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hw
    exact hg.mul_mem (hsub ha) (hsub hb)
  have := (CompleteViews.Rates.circle_missing h.base.unit hm).2
  have := card_le_card h₁
  omega

end Turn

end Directions
