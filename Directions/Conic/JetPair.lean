module

public import Directions.Conic.JetWeights

/-!
# Opposite values at a crossing
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def rest (P : Finset ℂ) (x y : ℂ) :=
  ∏ z∈(P.erase x).erase y, (track x-track z)

theorem peel (hy : y∈P) (he : x≠y) :
    gaps P x=rest P x y*(track x-track y) :=
  (prod_erase_mul (P.erase x) (fun z => track x-track z)
    (mem_erase.mpr ⟨he.symm,hy⟩)).symm

theorem rest_eval (ht : (track x).eval t=(track y).eval t) :
    (rest P x y).eval t=(rest P y x).eval t := by
  simp only [rest,eval_prod,eval_sub,ht,erase_right_comm]

theorem rest_nonzero (hp : Regular P) (hx : x∈P) (hy : y∈P)
    (he : x≠y) (ht : slope x y=t) : (rest P x y).eval t≠0 := by
  rw [rest,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro z hz
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  rw [eval_sub]
  apply sub_ne_zero.mpr
  intro h
  have ht' := (collision (hp.re_ne hx (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)).mp h
  exact hzy (slope_injective hp hx hz (mem_erase.mpr ⟨he.symm,hy⟩) (ht'.trans ht.symm))

theorem opposite (hp : Regular P) (hx : x∈P) (hy : y∈P)
    (he : x≠y) (ht : slope x y=t) :
    (weight P x).eval t = -(weight P y).eval t := by
  have hw := fundamental hp hx
  rw [peel hy he,←mul_assoc] at hw
  have ha : track x-track y≠0 := by
    intro heq
    rw [heq,mul_zero] at hw
    exact packet_ne _ hw.symm
  have hw' := fundamental hp hy
  rw [peel hx he.symm,←mul_assoc,←neg_sub (track x),mul_neg,←neg_mul,←hw] at hw'
  have hh := congrArg (Polynomial.eval t) (mul_right_cancel₀ ha hw').symm
  rw [eval_mul,eval_neg,eval_mul,←neg_mul,←rest_eval ((collision (hp.re_ne hx hy he)).mpr ht)] at hh
  exact mul_right_cancel₀ (rest_nonzero hp hx hy he ht) hh

end Jet

end Directions
