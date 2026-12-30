/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSigns

/-!
# Completing three roots by the product from the opposite sign
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

variable {s t : ℂ} {U V : Finset ℂ} {z : ℂ} {y' : ℂ → ℂ}

open Polynomial in
theorem missing_root (P : ℂ[X]) (hd : P.natDegree ≤ 4)
    (hc : U.card = 3) (hn : 0 ∉ U) (hz : z ∉ U)
    (he : ∀ i ∈ U, P.eval i = 0) (hf : P.eval 0 = P.coeff 4 * (z * ∏ i ∈ U, i)) :
    P.eval z = 0 := by
  let W := insert z U
  let Q := ∏ i ∈ W, (X - C i)
  have hw : W.card = 4 := by rw [show W = insert z U from rfl, card_insert_of_notMem hz, hc]
  have hq : Q.natDegree = 4 := (natDegree_finsetProd_X_sub_C_eq_card W id).trans hw
  have hq' : Q.coeff 4 = 1 := by
    rw [← hq, coeff_natDegree]
    exact monic_prod_X_sub_C id W
  have hzero (i : ℂ) (hi : i ∈ W) : Q.eval i = 0 := by
    unfold Q
    rw [eval_prod]
    exact prod_eq_zero hi (by simp)
  have hconst : Q.eval 0 = z * ∏ i ∈ U, i := by
    have hi (i : ℂ) : (0:ℂ) - i = -1 * i := by ring
    unfold Q
    simp only [eval_prod, eval_sub, eval_X, eval_C, hi]
    change (∏ i ∈ W, (-1:ℂ) * id i) = _
    rw [prod_mul_distrib, prod_const, hw]
    norm_num [W, prod_insert hz]
  let R := P - C (P.coeff 4) * Q
  have hr : R.natDegree ≤ 4 := (natDegree_sub_le ..).trans
    (max_le hd ((natDegree_C_mul_le ..).trans hq.le))
  have hl : R.coeff 4 = 0 := by simp only [R, coeff_sub, coeff_C_mul, hq', mul_one, sub_self]
  have ht : (insert (0:ℂ) U).card = 4 := by rw [card_insert_of_notMem hn, hc]
  have hh (i) (h : i ∈ insert (0:ℂ) U) : R.eval (id i) = 0 := by
    simp only [R, id_eq, eval_sub, eval_mul, eval_C]
    rcases mem_insert.mp h with rfl | hi
    · rw [hf, hconst, sub_self]
    rw [he i hi, hzero i (mem_insert_of_mem hi), mul_zero, sub_zero]
  have H := fourth_product R (Function.injective_id.injOn) ht hr hh z
  unfold R at H hl
  rw [hl, zero_mul, eval_sub, eval_mul, hzero z (mem_insert_self ..), mul_zero, sub_zero] at H
  exact H

open Polynomial in
theorem complete (hf : F.Proper)
    (hc : U.card = 3) (hn : 0 ∉ U) (hz : z ∉ U)
    (he : ∀ i ∈ U, F.Holds i (y' i))
    (hg : ∀ i ∈ U, (G.scale s t).Holds (i^2) (y' i^2))
    (hv : foot F G t = head F G s t * (z * ∏ i ∈ U, i)) {w : ℂ}
    (hw : F.Holds z w) : (G.scale s t).Holds (z^2) (w^2) := by
  let H := G.scale s t
  let P := (C F.a * X + C F.b)^2*(C H.c * X^2 + C H.d) -
    (C H.a*X^2+C H.b)*(C F.c*X+C F.d)^2
  have hd : P.natDegree ≤ 4 := by unfold P; compute_degree
  have hl : P.coeff 4 = head F G s t := by
    have e : P.coeff 4 = F.a^2*H.c - H.a*F.c^2 := by unfold P; compute_degree!
    rw [e]
    unfold head H Form.scale
    ring
  have hh (i v : ℂ) (hi : F.Holds i v) : P.eval i = 0 ↔ H.Holds (i^2) (v^2) := by
    simp only [P, eval_sub, eval_mul, eval_X, eval_add, eval_C, eval_pow]
    have hn' := pow_ne_zero 2 (hf.den hi)
    unfold Form.Holds at hi ⊢
    rw [← hi, mul_pow, sub_eq_zero, mul_left_comm (H.a*i^2+H.b)]
    exact (mul_right_inj' hn').trans eq_comm
  apply (hh z w hw).mp
  refine missing_root P hd hc hn hz (fun i hi => (hh i _ (he i hi)).mpr (hg i hi)) ?_
  rw [hl, ← hv]
  simp [foot, P, H, Form.scale]

theorem sign_cube (hs : Sign s) : s^3 = s := by rcases hs with rfl | rfl <;> norm_num

theorem sign_distinct (hs : Sign s) : -s ≠ s := by rcases hs with rfl | rfl <;> norm_num

theorem sign_roots (hm : 0 < m) (hs : Sign s) (hz : z^m = -s) : z ∈ roots (2*m) := by
  rw [mem_roots (by omega), mul_comm, pow_mul, hz]
  rcases hs with rfl | rfl <;> norm_num

def Spare (F G : Form) (m : ℕ) (s t : ℂ) : Prop :=
  head F G s t ≠ 0 ∧ ∃ z : ℂ, z^m = -1 ∧ foot F G t = head F G s t * z

theorem Chart.spare (a : Chart T x y m F G) (hs : Sign s) (ht : Sign t)
    (hc : (cell T x y m (-s) t).card = 4) : Spare F G m s t := by
  have hn : Sign (-s) := by rcases hs with rfl | rfl <;> simp [Sign]
  obtain ⟨h,z,hz,hv⟩ := a.saturated hn ht hc
  have he : head F G (-s) t = -head F G s t := by simp [head]
  rw [he] at h hv
  exact ⟨neg_ne_zero.mp h, -z, by rw [a.odd.neg_pow,hz], by rw [hv,neg_mul,mul_neg]⟩

theorem triple_product (hf : ∀ i ∈ S, x i^m = s) (hc : S.card = 3) (hs : Sign s) :
    (∏ i ∈ S, x i)^m = s := by
  rw [← prod_pow, prod_congr rfl hf, prod_const, hc, sign_cube hs]

theorem Spare.extra (a : Spare F G m s t) (hf : F.Proper) (hm : 0 < m)
    (hc : U.card = 3) (hs : Sign s) (hu : ∀ i ∈ U, i^m = s)
    (he : ∀ i ∈ U, F.Holds i (y' i))
    (hg : ∀ i ∈ U, (G.scale s t).Holds (i^2) (y' i^2)) :
    ∃ z ∈ roots (2*m), z^m = -s ∧ ∀ w, F.Holds z w → (G.scale s t).Holds (z^2) (w^2) := by
  obtain ⟨_,u,hu',hv⟩ := a
  let D := ∏ i ∈ U, i
  have hd : D^m = s := triple_product (x := id) hu hc hs
  have hn : D ≠ 0 := fun h => hs.ne (by rw [← hd, h, zero_pow hm.ne'])
  let z := u / D
  have hz : z^m = -s := by
    rw [show z = u / D from rfl, div_pow, hu', hd]
    rcases hs with rfl | rfl <;> norm_num
  have hz' : z ∉ U := fun h => sign_distinct hs (hz.symm.trans (hu z h))
  have hn' : 0 ∉ U := fun h => hs.ne ((hu _ h).symm.trans (zero_pow hm.ne'))
  refine ⟨z, sign_roots hm hs hz, hz, fun w hw => complete hf hc hn' hz' he hg ?_ hw⟩
  change foot F G t = head F G s t * (u / D * D)
  rw [div_mul_cancel₀ _ hn, hv]

theorem Spare.forced (a : Spare F G m s t) (hs : Sign s)
    (hu : ∀ i ∈ S, x i^m = s) (hc : S.card = 3)
    (he : foot F G t = head F G s t * (z * ∏ i ∈ S, x i)) : z^m = -s := by
  obtain ⟨hn,w,hw,hv⟩ := a
  rw [mul_left_cancel₀ hn (hv.symm.trans he), mul_pow, triple_product hu hc hs] at hw
  rcases hs with rfl | rfl <;> simpa using hw

end Directions.BandGap.Lift.Fu
