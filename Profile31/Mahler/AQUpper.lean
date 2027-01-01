/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQSeparate

@[expose] public section
noncomputable section
open Finset Filter
open Directions.Critical.MeasureGrowth
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open Boundary.Words in
private theorem packing {A : Finset ℝ} {r s t : ℝ}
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


private theorem real_bound (u : ℝ) (hq : IsAlgebraic ℚ (u:ℂ)) (H n : ℕ) :
    ((digits H (u:ℂ) n).card:ℝ) ≤
      1+((n:ℝ)*H)^((minpoly ℚ (u:ℂ)).natDegree)*weightedMass (u:ℂ)^n := by
  let t := (n:ℝ)*H
  let s := t^((minpoly ℚ (u:ℂ)).natDegree-1) * weightedMass (u:ℂ) ^ n
  let r := (max 1 ‖(u:ℂ)‖)^n
  have h₁ := one_le_mass (u:ℂ)
  have hp := zero_lt_one.trans_le h₁
  have hr : 0<r := pow_pos (zero_lt_one.trans_le (le_max_left ..)) _
  have ht : 0≤t := by unfold t;positivity
  have hs : 0≤s := by unfold s;positivity
  have hd : t*s=((n:ℝ)*H)^(minpoly ℚ (u:ℂ)).natDegree * weightedMass (u:ℂ)^n := by
    unfold s t
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (minpoly.natDegree_pos hq.isIntegral)]
  have hm (x : ℝ) (hx : x∈Boundary.Words.digits H u n) : (x:ℂ) ∈ digits H (u:ℂ) n := by
    rw [digits_ofReal]
    exact mem_image_of_mem _ hx
  rw [digits_ofReal,card_image_of_injective _ Complex.ofReal_injective,←hd]
  apply packing hr hs ht
  · intro x hx y hy hxy
    have hu := separate_one hq (hm x hx) (hm y hy) (Complex.ofReal_injective.ne hxy)
    rwa [←Complex.ofReal_sub,Complex.norm_real (x-y),Real.norm_eq_abs,mul_assoc] at hu
  intro x hx y hy
  have hu := diameter (hm x hx) (hm y hy)
  rwa [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hu

theorem line_bound (hq : IsAlgebraic ℚ q) (hn : conj q = q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤ 1+((n:ℝ)*H)^((minpoly ℚ q).natDegree)*weightedMass q^n := by
  have he : (q.re:ℂ) = q := by
    refine Complex.ext rfl ?_
    have hv := congrArg Complex.im hn
    rw [Complex.conj_im] at hv
    rw [Complex.ofReal_im]
    linarith
  exact he ▸ real_bound q.re (he.symm ▸ hq) H n

theorem plane_bound (hq : IsAlgebraic ℚ q) (hn : conj q ≠ q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤ 2+8*((n:ℝ)*H)^((minpoly ℚ q).natDegree)*weightedMass q^n := by
  have hh := zero_lt_one.trans_le (one_le_mass q)
  let t := (n:ℝ)*H
  let s := t^((minpoly ℚ q).natDegree-2) * weightedMass q ^ n
  let r := (max 1 ‖q‖)^n
  have hr : 0<r := pow_pos (zero_lt_one.trans_le (le_max_left ..)) _
  have hp : 0≤t := by unfold t;positivity
  have hs : 0≤s := by unfold s;positivity
  have hd : 8*t^2*s=8*((n:ℝ)*H)^(minpoly ℚ q).natDegree * weightedMass q^n := by
    unfold s t
    rw [mul_assoc,←mul_assoc (_^2:ℝ),←pow_add,Nat.add_sub_of_le (degree_two hq hn),mul_assoc]
  rw [←hd]
  apply planar_packing hr hs hp _ (fun _ hx _ hy => diameter hx hy)
  intro x hx y hy hxy
  have hu := separate_two hq hn hx hy hxy
  rw [mul_assoc] at hu
  exact hu

end Height

/-- Sharp exponential upper bound for any real or complex algebraic
parameter, including a nonmonic primitive integer minimal polynomial. -/
theorem digits_upper_algebraic (hq : IsAlgebraic ℚ q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤
      2+8*((n:ℝ)*H)^((minpoly ℚ q).natDegree)*weightedMass q^n := by
  by_cases hn : conj q = q
  · apply (Height.line_bound hq hn H n).trans
    have hh := zero_lt_one.trans_le (Height.one_le_mass q)
    linarith [show 0 ≤ ((n:ℝ)*H)^((minpoly ℚ q).natDegree)*weightedMass q^n by positivity]
  exact Height.plane_bound hq hn H n

end ComplexGap


end Directions.Critical
