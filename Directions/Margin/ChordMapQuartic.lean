module

public import Directions.Margin.JamisonAffineChords

/-!
# An arbitrary circle meets a noncircular affine circle in at most four points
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

theorem circle_identity (F : PlaneMap) (hu : ‖x‖ = 1) (he : ‖F x - v‖ = r) :
    (hol F*x^2+(F 0-v)*x+anti F) *
      (conj (anti F)*x^2+conj (F 0-v)*x+conj (hol F)) = (↑(r^2) : ℂ)*x^2 := by
  rw [← he,← normSq_eq_norm_sq,← mul_conj,map_formula F x]
  simp only [map_add,map_mul,map_sub,starRingEnd_self_apply]
  rw [← inv_eq_conj hu]
  have hn := unit_ne hu
  field_simp
  ring

open Polynomial in
theorem circle_four (hF : ¬round F) (hu : ∀ x ∈ P, ‖x‖ = 1)
    (he : ∀ x ∈ P, ‖F x - v‖ = r) : P.card ≤ 4 := by
  let Q : ℂ[X] := (C (hol F)*X^2+C (F 0-v)*X+C (anti F)) *
    (C (conj (anti F))*X^2+C (conj (F 0-v))*X+C (conj (hol F))) - C (↑(r^2) : ℂ)*X^2
  have hd : Q.natDegree ≤ 4 := by
    unfold Q
    compute_degree
  have hz : Q ≠ 0 := by
    suffices Q.eval 0 ≠ 0 from fun h => this (by rw [h,eval_zero])
    unfold round at hF
    rw [not_or] at hF
    simp [Q,hF.1,hF.2]
  by_contra! hf
  apply hz
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ P _ (hd.trans_lt hf)
  intro x hx
  simp only [Q,eval_sub,eval_mul,eval_add,eval_C,eval_X,eval_pow]
  exact sub_eq_zero.mpr (circle_identity F (hu x hx) (he x hx))

end Chord

end Directions
