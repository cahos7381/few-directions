module

public import Directions.Conic.SpinEllipse

/-!
# A neighbouring pair drawn from dense regions of the sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Wiring.Local
variable {I : Finset ℕ}

theorem blocks_pair (hq : Blocks P I W) (hi : 0<I.card) :
    ∃ i∈I, 10^14*W*vacancies P i ≤ P.card := by
  have h₀ := hq 0 (by omega)
  have h₁ := hq 1 (by omega)
  simp only [Nat.add_zero] at h₀
  have h : (∑ i∈I,10^14*W*vacancies P i)≤I.card*P.card := by
    rw [←Finset.mul_sum]
    unfold vacancies
    rw [Finset.sum_add_distrib,mul_add]
    linarith only [h₀,h₁]
  by_contra! he
  have ht := Finset.sum_lt_sum_of_nonempty (card_pos.mp hi) he
  rw [Finset.sum_const,smul_eq_mul] at ht
  exact h.not_gt ht

theorem near_ellipse (hP : Regular P)
    (hw : 0<W) (hn : 10^10*W^8*2^7≤P.card)
    (hm : (lines P).card+7≤2*P.card) (hi : 99*P.card≤100*W*I.card)
    (hq : Blocks P I W) : EllipseOrCentre P := by
  have hl := Nat.one_le_pow 8 W hw
  obtain ⟨A,ha,hc,he,-⟩ := direction_blocks_conic hP.gen hP.sep hw (by decide) hn (by omega) hi hq
  apply seven_of_alternatives hP.gen hm
  exact Corners.alternatives_of_large_conic hP.gen ha hc (by omega) (by omega)

end Turn

end Directions
