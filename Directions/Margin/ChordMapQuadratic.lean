module

public import Directions.Margin.ChordMapLinear

/-!
# A separated formula in the quotient and product of two unit points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

def mean (F : PlaneMap) := hol F * conj (hol F) + anti F * conj (anti F)
def tilt (F : PlaneMap) := hol F * conj (anti F)

theorem tilt_ne (hF : ¬round F) : tilt F ≠ 0 := by
  unfold round at hF
  rw [not_or] at hF
  simp [tilt,hF.1,hF.2]

theorem chord_expansion (F : PlaneMap) (x y : ℂ) :
    (↑(‖F x - F y‖ ^ 2) : ℂ) =
      mean F * (x-y) * (conj x-conj y) + tilt F * (x-y)^2 +
      conj (tilt F) * (conj x-conj y)^2 := by
  rw [← normSq_eq_norm_sq,← mul_conj,map_diff,mean,tilt]
  simp only [map_add,map_mul,map_sub,starRingEnd_self_apply]
  ring

theorem chord_factor (F : PlaneMap) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (↑(‖F x - F y‖ ^ 2) : ℂ) =
      (2 - x/y - y/x) * (mean F - tilt F * (x*y) - conj (tilt F) / (x*y)) := by
  rw [chord_expansion,← inv_eq_conj hx,← inv_eq_conj hy]
  have ha := unit_ne hx
  have hb := unit_ne hy
  field_simp
  ring

theorem radial_factor (F : PlaneMap) (hx : ‖x‖ = 1) :
    (↑(‖F x - F 0‖ ^ 2) : ℂ) =
      mean F + tilt F * x^2 + conj (tilt F) / (x^2) := by
  rw [chord_expansion,map_zero,sub_zero,sub_zero,← inv_eq_conj hx]
  have ha := unit_ne hx
  field_simp

end Chord

end Directions
