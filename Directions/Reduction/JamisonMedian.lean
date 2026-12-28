module

public import Directions.Reduction.MiddleCenter

/-!
# Odd sets with one fewer direction than points have a unique balanced center
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Median
variable {P : Finset ℂ} {a : ℂ}

theorem jamison_critical_center (hn : ¬Collinear ℝ (P : Set ℂ))
    (hd : (lines P).card + 1 = P.card) :
    ∃! o, o∈P ∧ ∀ x∈P, x≠o →
      (P.filter fun y => ∃ r : ℝ, 0 < r ∧ y-o = r • (x-o)).card =
      (P.filter fun y => ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o)).card := by
  rw [card_lines] at hd
  exact Median.center hn hd

theorem jamison_stationary_median (ha : Balanced P a) (F : PlaneMap)
    (hs : Set.InjOn Complex.re (↑(P.image F) : Set ℂ)) :
    2*((P.filter fun x => (F x).re < (F a).re).card)+1=P.card := by
  have h := ((affine_balance F ha.1).mpr ha).half hs
  have he : Wiring.lower (P.image F) 0 (F a) =
      (P.filter fun x => (F x).re < (F a).re).image F := by
    ext x
    simp only [Wiring.lower,mem_filter,mem_image,Wiring.precedes,Nat.zero_le,
      and_true,Nat.not_lt_zero,and_false,or_false]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,he⟩
      exact ⟨z,⟨hz,he⟩,rfl⟩
    rintro ⟨z,⟨hz,he⟩,rfl⟩
    exact ⟨⟨z,hz,rfl⟩,he⟩
  unfold Ungar.slot at h
  rwa [he,card_image_of_injective _ F.injective,card_image_of_injective _ F.injective] at h

end Directions
