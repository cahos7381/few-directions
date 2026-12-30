module

public import Addenda.Configurations.Rim28Opposite

/-!
# Sixteen product pairs on two odd polygons a quarter-turn apart
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions

open Biquad Biquad.Dyadic Directions.Torsion

theorem jamison_torsion_rim_16 {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D : ℂ}
    (hh : 0 < h) (ho : Odd h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hs : ∀ p ∈ S, p.1^h = 1 ∧ (p.2^h = 1 ∨ p.2^h = -1) ∨
      (p.1^h)^2 = -1 ∧ p.2^h = Complex.I^h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 16 := by
  let Q : Quad := ⟨-d/D,-e/D,-f/D,div_ne_zero (neg_ne_zero.mpr hd) hD,
    div_ne_zero (neg_ne_zero.mpr hf) hD⟩
  have he (p) (hp : p ∈ S) : Q.Holds p.1 p.2 := by
    have hx : p.1 ≠ 0 := by
      intro hz
      have h := hs p hp
      norm_num [hz,zero_pow hh.ne'] at h
    apply (Q.rect hx).mpr
    simp only [Q]
    field_simp
    linear_combination -hPQ p hp
  let R (p : ℂ × ℂ) := p.1^h = 1 ∧ Sign (p.2^h)
  have hz : (Complex.I^h)^2 = -1 := by rw [pow_right_comm,Complex.I_sq,ho.neg_one_pow]
  rw [←card_filter_add_card_filter_not (s := S) R]
  apply Rim28.signs ho hz _ _ (fun p hp => he p (mem_filter.mp hp).1)
    (fun p hp => he p (mem_filter.mp hp).1)
  · exact fun _ hp => (mem_filter.mp hp).2
  exact fun p hp => (hs p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2

end Directions
