module

public import Directions.Margin.Tint28Real

/-!
# Upper bounds for the part charged to each direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}


theorem shade_norm (A : Finset ℂ) (hu : ∀ w, ‖Z w‖ = 1) (d x : ℂ) :
    ‖shade A Z d x‖ ≤ 1 := by
  by_cases h : x ∈ A <;> simp [shade,h,hu]

theorem charge_four (A : Finset ℂ) (hu : ∀ w, ‖Z w‖ = 1) (d : ℂ) (e : ℂ × ℂ) :
    charge A Z d e ≤ 4 := by
  have h : ‖shade A Z d e.1 - shade A Z d e.2‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [shade_norm A hu d e.1,shade_norm A hu d e.2])
  unfold charge
  nlinarith [norm_nonneg (shade A Z d e.1 - shade A Z d e.2)]

theorem fixed_fee (h : Groups P A V E M δ) (hs : A ⊆ P)
    (hu : ∀ w, ‖Z w‖ = 1) (hd : d ∈ V) :
    ∑ e ∈ E d, charge A Z d e ≤ 2 * M d * A.card := by
  rw [sum_charge,←sum_shade hs hu d,mul_add]
  exact add_le_add
    (h.bound d hd _ (fun x hx => by simp [shade,(mem_sdiff.mp hx).2]))
    (h.bound d hd _ (fun x hx => by simp [shade,(mem_sdiff.mp hx).2]))

theorem fixed_total (h : Groups P A V E M δ) (hs : A ⊆ P)
    (hu : ∀ w, ‖Z w‖ = 1) :
    ∑ d ∈ V, ∑ e ∈ E d, charge A Z d e ≤
      2 * (2*((lines P).card:ℝ) - (2-δ)*P.card) * A.card := by
  refine (sum_le_sum (fun d hd => fixed_fee h hs hu hd)).trans ?_
  rw [←sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.budget (by norm_num))
    (by positivity)

end BandGap.Tint

end Directions
