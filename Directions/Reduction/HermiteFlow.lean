module

public import Directions.Reduction.HermiteWidth

/-!
# A skew edge circulation from the transverse derivative of the square table
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

def edgeScale (P : Finset ℂ) (x y : ℂ) :=
  (x.re-y.re) * (rest P x y).eval (slope x y)

def flow (P : Finset ℂ) (Q : ℝ[X][X]) (x y : ℂ) :=
  (prime Q x).eval (slope x y) / edgeScale P x y

theorem scale_nonzero (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    edgeScale P x y ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (hp.re_ne hx hy hne)) (rest_nonzero hp hx hy hne rfl)

theorem scale_value (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    edgeScale P x y = Jet.scale P x *
      ∏ z ∈ (P.erase x).erase y, (slope x y-slope x z) := by
  rw [edgeScale,rest,eval_prod,Jet.scale,←prod_erase_mul (P.erase x)
    (fun z => x.re-z.re) (mem_erase.mpr ⟨hne.symm,hy⟩),mul_comm _ (x.re-y.re),mul_assoc,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro z hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp (mem_erase.mp hz).2
  rw [track_sub (hp.re_ne hx hz hzx.symm),eval_mul,eval_sub,eval_X,eval_C,eval_C]

theorem skew (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (Q : ℝ[X][X]) :
    flow P Q x y = -flow P Q y x := by
  have hv := (collision (hp.re_ne hx hy hne)).mpr rfl
  rw [flow,flow,edgeScale,edgeScale,(collision (hp.re_ne hy hx hne.symm)).mp hv.symm,
    prime_value,prime_value,level,level,hv,rest_eval hv,← neg_sub x.re y.re,neg_mul,div_neg,
    neg_neg]

theorem vanish (hp : Regular P) (hq : Table P Q) (hx : x ∈ P)
    (hn : 3 ≤ P.card) (hl : 2*deficit P + 1 + k < P.card) :
    ∑ y ∈ P.erase x, slope x y ^ k * flow P Q x y = 0 := by
  have h := Jet.lower hp.1 hn
  have hh := Jet.count hp (by omega)
  rw [Turn.slope_count hp] at hh
  have hd := prime_degree (k:=2*deficit P-1) hp hq hx (by omega) (by omega)
  let W := X^k * prime Q x
  have he : W.natDegree < (P.erase x).card-1 := by
    rw [card_erase_of_mem hx]
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow,natDegree_X];omega
  have hg : W.degree < ((P.erase x).card : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show W.natDegree < (P.erase x).card by omega))
  have hw := Lagrange.coeff_eq_sum (slope_injective hp hx) hg
  rw [coeff_eq_zero_of_natDegree_lt he] at hw
  rw [← zero_div (Jet.scale P x),hw,Finset.sum_div]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  rw [flow,scale_value hp hx hy hne.symm,div_div,mul_comm (Jet.scale P x),
    show W = X^k * prime Q x from rfl,eval_mul,eval_pow,eval_X,mul_div_assoc]

end Hermite

end Directions
