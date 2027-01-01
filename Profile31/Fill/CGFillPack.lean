/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillSeparate
public import Lehmer31.ComplexPacking.CGUpper

@[expose] public section
noncomputable section
open Finset Filter
open Directions.Critical.MeasureGrowth
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! A packing bound for complex digit alphabets at roots of arbitrary
integer polynomials. The real line estimate uses the same telescoping
argument as the private packing lemma of Garsia. -/

open Polynomial
open scoped ComplexConjugate

variable {P : ℤ[X]} {n H : ℕ} {q : ℂ}

private theorem line_packing {A : Finset ℝ} {r s t : ℝ}
    (hr : 0<r) (hs : 0≤s) (ht : 0≤t)
    (h : ∀ x∈A, ∀ y∈A, x≠y → r ≤ |x-y| * s)
    (hd : ∀ x∈A, ∀ y∈A, |x-y| ≤ t*r) :
    (A.card:ℝ) ≤ 1+t*s := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · rw [card_empty,Nat.cast_zero];positivity
  let k := A.card-1
  have hk : k+1=A.card := Nat.sub_add_cancel (card_pos.mpr ha)
  have hu : (∑ _i ∈ range k, r) ≤ ∑ i ∈ range k, (value A (i+1)-value A i)*s := by
    apply sum_le_sum
    intro i hi
    have hi' : i+1<A.card := by have := mem_range.mp hi;omega
    have hh := value_lt (Nat.lt_succ_self i) hi'
    have he := h _ (value_mem hi') _ (value_mem ((Nat.lt_succ_self i).trans hi')) hh.ne'
    rwa [abs_of_pos (sub_pos.mpr hh)] at he
  rw [sum_const,card_range,nsmul_eq_mul,←sum_mul,sum_range_sub] at hu
  have he := hd _ (value_mem (show k<A.card by omega)) _ (value_mem (card_pos.mpr ha))
  have hl := mul_le_mul_of_nonneg_right ((le_abs_self _).trans he) hs
  have hm : (k:ℝ) ≤ t*s := le_of_mul_le_mul_right (by
    calc
      _ ≤ _ := hu.trans hl
      _ = _ := by ring) hr
  rw [←hk,Nat.cast_add,Nat.cast_one]
  linarith

theorem real_case (u : ℝ) (hp : P ≠ 0) (hq : (complexify P).eval (u:ℂ)=0)
    (ht : 1 ≤ (n:ℝ)*H) :
    ((digits H (u:ℂ) n).card:ℝ) ≤
      1+((n:ℝ)*H)^P.natDegree*(complexify P).mahlerMeasure^n := by
  have hq' : (u:ℂ) ∈ (complexify P).roots := (Polynomial.mem_roots (complexify_ne hp)).mpr hq
  obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem hq'
  have hd : 1 ≤ P.natDegree := by
    have hi := root_card P
    rw [hr,Multiset.card_cons] at hi
    omega
  have hm : 1 ≤ (complexify P).mahlerMeasure := one_le_mahlerMeasure_of_ne_zero hp
  let t := (n:ℝ)*H
  let s := t^(P.natDegree-1)*(complexify P).mahlerMeasure^n
  have he : t*s=t^P.natDegree*(complexify P).mahlerMeasure^n := by
    unfold s
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel hd]
  have hs : 0 ≤ s := by unfold s t; positivity
  have hl (x : ℝ) (hx : x ∈ Boundary.Words.digits H u n) : (x:ℂ) ∈ digits H (u:ℂ) n := by
    rw [digits_ofReal]
    exact mem_image_of_mem _ hx
  rw [digits_ofReal,card_image_of_injective _ Complex.ofReal_injective,←he]
  apply line_packing (pow_pos (wt_pos (u:ℂ)) n) hs (show 0 ≤ t by unfold t;positivity)
  · intro x hx y hy hxy
    have hv := separate_one hp hq ht (hl _ hx) (hl _ hy) (by exact_mod_cast hxy)
    rwa [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hv
  intro x hx y hy
  have hv := diameter (hl _ hx) (hl _ hy)
  rwa [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hv

theorem complex_case (hcq : conj q ≠ q) (hp : P ≠ 0) (hq : (complexify P).eval q=0)
    (ht : 1 ≤ (n:ℝ)*H) :
    ((digits H q n).card:ℝ) ≤
      2+8*((n:ℝ)*H)^P.natDegree*(complexify P).mahlerMeasure^n := by
  have hq' : q ∈ (complexify P).roots := (Polynomial.mem_roots (complexify_ne hp)).mpr hq
  obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem hq'
  have hd : 2 ≤ P.natDegree := by
    have hu : conj q ∈ (complexify P).roots :=
      (Polynomial.mem_roots (complexify_ne hp)).mpr (by rw [IsRoot.def,conjugate,hq,map_zero])
    rw [hr,Multiset.mem_cons] at hu
    obtain ⟨S,hs⟩ := Multiset.exists_cons_of_mem (hu.resolve_left hcq)
    have hi := root_card P
    rw [hr,hs,Multiset.card_cons,Multiset.card_cons] at hi
    omega
  have hm : 1 ≤ (complexify P).mahlerMeasure := one_le_mahlerMeasure_of_ne_zero hp
  let t := (n:ℝ)*H
  let s := t^(P.natDegree-2)*(complexify P).mahlerMeasure^n
  have he : 8*t^2*s=8*t^P.natDegree*(complexify P).mahlerMeasure^n := by
    unfold s
    rw [mul_assoc,←mul_assoc (_^2:ℝ),←pow_add,Nat.add_sub_of_le hd,mul_assoc]
  have hs : 0 ≤ s := by unfold s t; positivity
  rw [←he]
  apply planar_packing (pow_pos (wt_pos q) n) hs (show 0 ≤ t by unfold t;positivity)
  · exact fun _ hx _ hy hxy => separate_two hp hq hcq ht hx hy hxy
  exact fun _ hx _ hy => diameter hx hy

theorem count_mahler (hp : P ≠ 0) (hq : (complexify P).eval q=0) (n H : ℕ) :
    ((digits H q n).card:ℝ) ≤
      2+8*((n:ℝ)*H)^P.natDegree*(complexify P).mahlerMeasure^n := by
  have hm : 1 ≤ (complexify P).mahlerMeasure := one_le_mahlerMeasure_of_ne_zero hp
  have hh : 0 ≤ ((n:ℝ)*H)^P.natDegree*(complexify P).mahlerMeasure^n := by positivity
  by_cases ht : 1 ≤ (n:ℝ)*H
  · by_cases hcq : conj q ≠ q
    · exact complex_case hcq hp hq ht
    have he := Complex.conj_eq_iff_re.mp (not_not.mp hcq)
    have hu := real_case q.re hp (he.symm ▸ hq) ht
    rw [he] at hu
    linarith
  have hn : n*H < 1 := by exact_mod_cast lt_of_not_ge ht
  have he := Nat.mul_eq_zero.mp (show n*H=0 by omega)
  have hu : (digits H q n).card ≤ 1 := by
    rcases he with rfl|rfl
    · simp [digits]
    cases n <;> simp [digits]
  linarith [show ((digits H q n).card:ℝ) ≤ 1 by exact_mod_cast hu]

end Directions.Critical.ComplexGap.Fill
