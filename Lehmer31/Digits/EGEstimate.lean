/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.EGCover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

namespace Alphabet
open Complex
variable {L : Type*} [Field L] [Algebra ℚ L] {a b α : L} {K m k : ℕ}

variable {σ : Fin m → (L →ₐ[ℚ] ℂ)} {R : ℝ}

theorem Covers.lower (h : Covers σ α R K n) (hr : 0<R) :
    (∏ i, ‖step σ α i‖)^n ≤ ((box K α n).card:ℝ) := by
  let S := box K α n
  have hh := cover_volume hr (t:=fun i => ‖step σ α i‖^n) (fun _ => by positivity)
    (S ×ˢ S) (fun p => place σ p.1 p.2) (by
      intro z hz
      obtain ⟨a,ha,b,hb,he⟩ := h z hz
      exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩)
  rw [prod_pow,card_product,Nat.cast_mul,←sq] at hh
  exact le_of_sq_le_sq hh (by positivity)

theorem large_digits (φ : L →+* ℝ) (α : L)
    (σ : Fin m → (L →ₐ[ℚ] ℂ))
    (hs : Function.Injective (step σ α))
    (hu : ∀ i, step σ α i≠0) :
    ∃ H : ℕ, ∀ H'≥H, ∀ n : ℕ, (∏ i, ‖step σ α i‖)^n ≤
      ((digits H' (φ α) n).card:ℝ) := by
  by_cases hm : 0<m
  · obtain ⟨K,hK⟩ := covers_block hs
    refine ⟨2*K+1,fun H' hH n => ?_⟩
    have hh := (hK.mul hu n).lower (radius_pos _)
    rw [box_size φ] at hh
    apply (from_multiple hm hh).trans
    exact_mod_cast (card_le_card (inclusion hH) :
      (digits (2*K+1) (φ α) n).card ≤ (digits H' (φ α) n).card)
  have he : m=0 := by omega
  subst m
  refine ⟨2,fun H' hH n => ?_⟩
  have hh := card_pos.mpr (show (digits H' (φ α) n).Nonempty from
    ⟨_,digit_zero hH (φ α) n⟩)
  rw [prod_of_isEmpty,one_pow]
  exact_mod_cast hh

end Alphabet

end MeasureGrowth


end Directions.Critical
