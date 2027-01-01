/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.DimEntropy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Dimension
open Fibres Real
variable {A : Finset ℂ} {e : ℕ} {ι : Type*} {v : ι → ℂ}

variable {ρ r : ℕ} {t a : ℂ}

/-- A finite nonempty set cannot be invariant under a nontrivial translation. -/
theorem step_pos (ha : A.Nonempty) (ht : t ≠ 0) (hs : Step A r t) : 0 < r := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy, _⟩ := endpoint hx (AddSubgroup.mem_zmultiples t) ht
  exact lt_of_lt_of_le (card_pos.mpr ⟨y, hy⟩) hs.2

/-- Affine images along inexpensive words carry the original translation with unchanged loss. -/
theorem hit (hc : 2*ρ ≤ A.card) (hg : Action A ρ a) (hs : Step A r t)
    (hr : 0 < r) (hk : r ≤ A.card)
    {H : AddSubgroup ℂ} (hv : a*t ∈ H) (hn : a*t ≠ 0) :
    (A.card:ℝ)/2 * (log ((A.card:ℝ)/r)-1) ≤ entropy A H := by
  obtain ⟨b, _, h⟩ := hg
  let f : ℂ → ℂ := fun x => a*x+b
  have hl : (A.card:ℝ) - (A.card:ℝ)/2 ≤ ((A ∩ A.image f).card : ℝ) := by
    have u := card_inter_add_card_sdiff (A.image f) A
    rw [card_image_of_injective _ h.1, inter_comm] at u
    have y := h.2
    have z : A.card ≤ 2 * (A ∩ A.image f).card := by dsimp [f] at *; omega
    linarith only [show (A.card:ℝ) ≤ 2 * ((A ∩ A.image f).card:ℝ) by exact_mod_cast z]
  have hb : (ends (A.image f) (a*t)).card ≤ r := by
    rw [translate_image A t (a*t) h.1 (by intro x; ring)]
    exact hs.2
  refine le_trans (le_of_eq ?_) (Fibres.lower hv hn (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hk)
    hl (Nat.cast_le.mpr hb))
  ring

/-- A rank bound for any collection of independent multipliers of cheap affine words. -/
theorem ranks (ha : A.Nonempty) (ht : t ≠ 0) (hs : Step A r t) (hk : r ≤ A.card)
    (hc : 2*ρ ≤ A.card) (hv : LinearIndependent ℚ v) (s : Finset ι)
    (hg : ∀ i ∈ s, Action A ρ (v i)) :
    (s.card:ℝ) * (log ((A.card:ℝ)/r)-1) ≤ 2 * log A.card := by
  let w := fun i => v i * t
  have hw : LinearIndependent ℚ w := hv.map' (LinearMap.mulRight ℚ t)
    (LinearMap.ker_eq_bot.mpr (by intro x y h; exact mul_right_cancel₀ ht h))
  have hsum : ∑ _i ∈ s, (A.card:ℝ)/2 * (log ((A.card:ℝ)/r)-1)
      ≤ (A.card:ℝ)*log A.card :=
    (sum_le_sum (fun i hi => hit hc (hg i hi) hs (step_pos ha ht hs) hk
      (mem_flat w i) (hw.ne_zero i))).trans (flag hw A s)
  rw [sum_const, nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha))
  linarith only [hsum]

end Dimension

end ComplexGap


end Directions.Critical
