/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Quantitative.CGScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! The unrestricted multiplier estimate with the Dobrowolski loss.
No form of the Lehmer conjecture is assumed. -/

open Real Effective

theorem unconditional_affine {S : Finset Chart} {A : Finset ℂ} {e : ℕ}
    (hs : Active S) (h : ∀ w∈S, Near A e (act w)) :
    let z := cost A.card S.card
    (A.card:ℝ) * correction z ^ 3 ≤ (456 * 2^42) * e * z := by
  intro z
  have hz := cost_lower A.card S.card
  have hp := correct_pos hz
  obtain ⟨g,hg,hi⟩ := hs.multiplier
  obtain ⟨d,hd,hu,hl⟩ := length_choice (base_gt hz) A.card (zero_lt_one.trans hs.card)
  have hk : A.card ≤ 456*e*d := by
    by_contra! hn
    apply hl.not_ge
    have h₁ := pow_le_pow_left₀ (zero_lt_one.trans (base_gt hz)).le (local_gain hz hd hu) d
    rw [←exp_natCast_mul] at h₁
    have h₂ := h₁.trans (word_count (hs.regular _ hg) hi hd)
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤(S.card:ℝ))).trans ?_
    exact_mod_cast growth_test hs h hg hd hn
  have hz' : 1≤z := hz
  have hp' : 0<correction z := hp
  calc
    _ ≤ (456*e*(d:ℝ))*correction z^3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ ≤ (456*e*(budget (base z)*z))*correction z^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    _ = (budget (base z)*correction z^3) * (456*e*z) := by ring
    _ ≤ 2^42 * (456*e*z) := mul_le_mul_of_nonneg_right (budget_bound hz') (by positivity)
    _ = _ := by ring

theorem unconditional_directions {T : Finset Point} {A : Finset ℂ}
    (ht : Admissible T) (ha : 2≤A.card) :
    let z := cost A.card T.card
    let L := 1+log z
    (A.card:ℝ) * ((1+log L)/L)^3 ≤ (456*2^42) * excess A T * z := by
  obtain ⟨p,hp,hs⟩ := chart_active ht
  have hu := unconditional_affine (A:=A) (e:=excess A T) hs (by
    intro t hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    exact transversal_near ha ht.external hp hz)
  rw [card_image_of_injOn (chart_injective (ht.external p hp) ht.external)] at hu
  exact hu

end ComplexGap

end Directions.Critical
