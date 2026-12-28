module

public import Directions.NearMinimum.LowRowsNewton

/-!
# A degree six bound on the number of rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

open Polynomial

def revPower (X V W : Finset ℂˣ) (j : ℕ) : ℂ[X] :=
  C (powerSum W j)*Polynomial.X^(2*j)-C (powerSum X j)*Polynomial.X^j+C (powerSum V j)

def sixth (X V W : Finset ℂˣ) : ℂ[X] :=
  (revPower X V W 1)^3-C 3*revPower X V W 1*revPower X V W 2+C 2*revPower X V W 3

theorem sixth_degree (X V W : Finset ℂˣ) : (sixth X V W).natDegree≤6 := by
  unfold sixth revPower
  compute_degree

theorem sixth_val (X V W : Finset ℂˣ) :
    (sixth X V W).eval 0 = newtonThree (powerSum V 1) (powerSum V 2) (powerSum V 3) := by
  simp [sixth,revPower,newtonThree]

namespace Charted
variable (h : Charted X A V W)
include h

theorem rev_eval (ha : a∈A) (j : ℕ) :
    (revPower X V W j).eval (a:ℂ)⁻¹ = (a:ℂ)⁻¹^(2*j)*powerSum (spare X V W a) j := by
  simp only [revPower,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,h.spare_power ha,
    inv_pow,show 2*j=j*2 by omega,pow_mul]
  have ha' := a.ne_zero
  field_simp

theorem root_sixth (ha : a∈A) (hs : W.card<X.card) : (sixth X V W).eval (a:ℂ)⁻¹=0 := by
  have hc := h.spare_count ha
  have he := newton_small (V:=spare X V W a) (by omega)
  simp only [sixth,eval_add,eval_sub,eval_mul,eval_C,eval_pow,h.rev_eval ha]
  exact (newton_scale _ _ _ _).trans (by rw [he,mul_zero])

theorem at_most_six (hs : W.card<X.card) : A.card≤6 := by
  by_contra! hA
  let S := (coords A).image (·⁻¹)
  have hn : 6<S.card := by rwa [show S.card=A.card by
    rw [show S=(coords A).image (·⁻¹) from rfl,card_image_of_injective _ inv_injective,card_coords]]
  have he : sixth X V W = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S _ ((sixth_degree X V W).trans_lt hn)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact h.root_sixth ha hs
  exact newton_ne h.three ((sixth_val X V W).symm.trans (by rw [he,eval_zero]))

end Charted

end CompleteViews.Floor

end Directions
