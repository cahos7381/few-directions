/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.NearMinimum.LinearPrincipal

/-!
# A direction budget relative to the size of a conic trace
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fraction


open LinearBound

variable {P A : Finset ℂ} {D K : ℕ} {f : ℂ → Prop}

/-- Apply the fan estimate with the budget measured against the trace itself. -/
theorem trace (hd : 2 ≤ K) (hf : Standard f)
    (hs : A ⊆ P) (hu : ∀ x ∈ A, f x) (ho : ∀ x ∈ P \ A, ¬f x)
    (ha : 6000000*K^7 ≤ A.card) (hm : (codes P).card ≤ K*A.card) :
    Principal P A f K := by
  have hg := hf.general hu
  have h := size_of_core hg (Subset.refl _) hd ha (by omega)
    ((card_le_card (codes_mono hs)).trans hm)
  refine ⟨hf,hs,hu,ho,?_⟩
  by_contra! he
  obtain ⟨I,hi,hj,hI⟩ := representatives _ he
  have hl := (hf.intersections h hu ho).gain (by omega) hg hs (erase_subset ..)
    hi hj (by omega)
  rw [hI] at hl
  have := h.span
  have := Nat.one_le_pow 2 K (show 0<K by omega)
  linarith

theorem sharpen (hd : 2 ≤ D) (hK : D ≤ K) (hf : Standard f)
    (hs : A ⊆ P) (hu : ∀ x ∈ A, f x) (ho : ∀ x ∈ P \ A, ¬f x)
    (ha : 6000000*K^7 ≤ A.card) (hm : (codes P).card ≤ K*A.card)
    (hc : (codes P).card ≤ D*P.card) : Principal P A f D := by
  have he := (trace (hd.trans hK) hf hs hu ho ha hm).bound
  have h₀ := Nat.pow_le_pow_right (show 0<K by omega) (by decide : 1≤7)
  rw [pow_one] at h₀
  have hl : 2*P.card ≤ 3*A.card := by omega
  have h₁ := le_trans (Nat.mul_le_mul_left 6000000 (Nat.pow_le_pow_left hK 7)) ha
  have hg := hf.general hu
  have h := size_of_core hg hs hd h₁ hl hc
  exact ⟨hf,hs,hu,ho,(hf.intersections h hu ho).orbits hd hg hs h₁ hl hc⟩

end Directions.BandGap.Lift.Fraction
