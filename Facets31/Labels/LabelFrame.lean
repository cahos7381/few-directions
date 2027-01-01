/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelAxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}

structure Frame (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (C e : ℕ) where
  independent : AlgebraicIndependent ℚ q
  vectors : LinearIndependent (field q) v
  step : ∀ j, Step A (C*e) (v j)
  target : Finset ℂ
  includeBase : A⊆target
  bound : target.card ≤ A.card+e
  offset : Fin d → ℂ
  into : ∀ i, A.image (fun x => q i*x+offset i) ⊆ target

def shift : Option (Fin d) → Grid d
  | none => 0
  | some i => unit i

variable (h : Frame q v A C e)

def Frame.move : Option (Fin d) → ℂ → ℂ
  | none => id
  | some i => fun x => q i*x+h.offset i

include h in
theorem Frame.action (i : Fin d) : Action A e (q i) := by
  have hi := base_ne h.independent i
  refine ⟨h.offset i,hi,fun x y he => mul_left_cancel₀ hi (add_right_cancel he),?_⟩
  apply (card_le_card (sdiff_subset_sdiff (h.into i) (Subset.refl _))).trans
  rw [card_sdiff_of_subset h.includeBase]
  have := h.bound
  omega

theorem Frame.move_into (i : Option (Fin d)) : A.image (h.move i) ⊆ h.target := by
  cases i with
  | none => simpa [move] using h.includeBase
  | some i => exact h.into i

theorem Frame.move_diff (i : Option (Fin d)) (y x : ℂ) :
    h.move i y - h.move i x = mono q (shift i)*(y-x) := by
  cases i with
  | none => simp [move,shift,mono]
  | some i =>
    have he := mono_step h.independent 0 i
    rw [zero_add,show mono q 0=1 by simp [mono],mul_one] at he
    simp only [move,shift,he,mul_sub,add_sub_add_right_eq_sub]

theorem mono_ne (hq : AlgebraicIndependent ℚ q) (a : Grid d) : mono q a≠0 :=
  prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (base_ne hq i)

theorem Frame.move_inj (i : Option (Fin d)) : Function.Injective (h.move i) := by
  intro x y he
  have hh := h.move_diff i x y
  rw [he,sub_self] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (mono_ne h.independent _))


end Label

end ComplexGap

end Directions.Critical
