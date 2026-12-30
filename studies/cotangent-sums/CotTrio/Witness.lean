/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.ResidueOrders

/-!
# Lifting the three residue types to primitive roots of unity
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

/-- One distinguished chord from each of the three candidate lists. -/
def Witness (p : ℂ) : Prop :=
  (∃ w : ℂ, IsPrimitiveRoot w 18 ∧ Through p w (w^16)) ∨
  (∃ w : ℂ, IsPrimitiveRoot w 30 ∧ Through p w (w^28)) ∨
  (∃ w : ℂ, IsPrimitiveRoot w 30 ∧ Through p (w^4) (w^5))

theorem exact18 (hx : x^9= -1) (h6 : x^6≠1) : IsPrimitiveRoot x 18 := by
  have hd : orderOf x ∣ 18 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 18=9*2 by decide,pow_mul,hx];norm_num)
  have h9 : ¬ orderOf x ∣ 9 := by rw [orderOf_dvd_iff_pow_eq_one,hx];norm_num
  have h : ∀ k : ℕ, k≤18 → k∣18 → ¬k∣9 → ¬k∣6 → k=18 := by decide
  exact IsPrimitiveRoot.iff_orderOf.mpr
    (h _ (Nat.le_of_dvd (by decide) hd) hd h9 (mt orderOf_dvd_iff_pow_eq_one.mp h6))

theorem exact30 (hx : x^15= -1) (h6 : x^6≠1) (h10 : x^10≠1) :
    IsPrimitiveRoot x 30 := by
  have hd : orderOf x ∣ 30 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show 30=15*2 by decide,pow_mul,hx];norm_num)
  have h15 : ¬ orderOf x ∣ 15 := by rw [orderOf_dvd_iff_pow_eq_one,hx];norm_num
  have h : ∀ k : ℕ, k≤30 → k∣30 → ¬k∣15 → ¬k∣6 → ¬k∣10 → k=30 := by decide
  exact IsPrimitiveRoot.iff_orderOf.mpr
    (h _ (Nat.le_of_dvd (by decide) hd) hd h15 (mt orderOf_dvd_iff_pow_eq_one.mp h6)
      (mt orderOf_dvd_iff_pow_eq_one.mp h10))

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a b c d s : κ}

theorem no_even_power (hr : Red ρ y d) (hn : d^n≠1) :
    y^(n*2)≠1 := by
  intro he
  rw [pow_mul] at he
  rcases sq_eq_one_iff.mp he with h|h
  · exact hn ((hr.pow n).eq Red.one h)
  exact hn ((hr.pow n).eq Red.neg_one h)

theorem exact_product (hm : Odd m) (hx : x^m=1) (hy : y^m= -1)
    (hr : Red ρ x c) (ht : Red ρ y d) (h : c*d^2=1) : x*y^2=1 := by
  have he : (x*y^2)^m=1 := by rw [mul_pow,hx,←pow_mul,mul_comm 2,pow_mul,hy];norm_num
  have hd := hr.mul (ht.pow 2)
  rw [h] at hd
  exact lift_pos hm he hd

theorem exact_45 (hm : Odd m) (hx : x^m=1) (hy : y^m= -1)
    (hr : Red ρ x c) (ht : Red ρ y d)
    (h : c^5=d ∧ d^3=1 ∧ d^2≠1 ∧ c^3≠1) (hc : Through p x y) :
    ∃ w : ℂ, IsPrimitiveRoot w 30 ∧ Through p (w^4) (w^5) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have h0 : d≠0 := by intro he;rw [he] at h₂;norm_num at h₂
  have y0 := ht.nonzero h0
  have x0 : x≠0 := hr.nonzero (by intro he;rw [he] at h₁;norm_num at h₁;exact h0 h₁.symm)
  have h5 : x^5= -y := by
    have he : (x^5*y⁻¹)^m= -1 := by
      rw [mul_pow,←pow_mul,mul_comm 5,pow_mul,hx,inv_pow,hy];norm_num
    have hd := (hr.pow 5).mul (ht.inv h0)
    rw [h₁,mul_inv_cancel₀ h0] at hd
    have h := lift_neg hm he hd
    rw [← div_eq_mul_inv,div_eq_iff y0] at h
    simpa using h
  have hy3 : y^3= -1 := by
    have he : (y^3)^m= -1 := by rw [←pow_mul,mul_comm 3,pow_mul,hy];norm_num
    have hd := ht.pow 3
    rw [h₂] at hd
    exact lift_neg hm he hd
  let w := y/x
  have hw5 : w^5=y := by
    rw [show w=y/x from rfl,div_pow,h5,div_eq_iff (neg_ne_zero.mpr y0)]
    linear_combination y^2*hy3
  have hw4 : w^4=x := by
    have hw0 : w≠0 := div_ne_zero y0 x0
    apply mul_right_cancel₀ hw0
    rw [←pow_succ,hw5,show w=y/x from rfl,mul_div_cancel₀ _ x0]
  refine ⟨w,exact30 ?_ ?_ ?_,by rwa [hw4,hw5]⟩
  · rw [show 15=5*3 by decide,pow_mul,hw5,hy3]
  · intro he
    apply h₄
    apply (hr.pow 3).eq Red.one
    rw [←hw4,←pow_mul,show 4*3=6*2 by decide,pow_mul,he,one_pow]
  · rw [show 10=5*2 by decide,pow_mul,hw5]
    exact fun e => h₃ ((ht.pow 2).eq Red.one e)

theorem witness_of_template (hm : Odd m) (hx : x^m=1) (hy : y^m= -1)
    (ha : a≠0) (hb : b≠0) (hr : Red ρ (axis x) a) (ht : Red ρ (axis y) b)
    (hs : a+b=s) (h : template s b) (hc : Through p x y) : Witness p := by
  obtain ⟨c,hr',hu⟩ := back ha hr
  obtain ⟨d,ht',hv⟩ := back hb ht
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have he := exact_product hm hx hy hr' ht' (reciprocal_pair hs h₁ hu hv)
    have h0 : y≠0 := by intro h;rw [h] at he;norm_num at he
    rcases h₂ with h₂|h₂
    · obtain ⟨h₃,h₄⟩ := ninth h₁ h₂ hv
      have hi := ht'.pow 9
      rw [h₃] at hi
      have he' : (y^9)^m= -1 := by rw [←pow_mul,mul_comm 9,pow_mul,hy];norm_num
      have hw := exact18 (lift_neg hm he' hi) (no_even_power ht' h₄)
      have hj : y^16=x := by apply mul_right_cancel₀ (pow_ne_zero 2 h0);rw [←pow_add,hw.pow_eq_one,he]
      exact Or.inl ⟨y,hw,by rw [hj];exact hc.swap⟩
    obtain ⟨h₃,h₄,h₅⟩ := fifteenth h₁ h₂ hv
    have hi := ht'.pow 15
    rw [h₃] at hi
    have he' : (y^15)^m= -1 := by rw [←pow_mul,mul_comm 15,pow_mul,hy];norm_num
    have hw := exact30 (lift_neg hm he' hi) (no_even_power ht' h₄) (no_even_power ht' h₅)
    have hj : y^28=x := by apply mul_right_cancel₀ (pow_ne_zero 2 h0);rw [←pow_add,hw.pow_eq_one,he]
    exact Or.inr (Or.inl ⟨y,hw,by rw [hj];exact hc.swap⟩)
  exact Or.inr (Or.inr (exact_45 hm hx hy hr' ht' (five_four hs h₂ h₁ hu hv) hc))

theorem Pencil.witness (o : Pencil ρ σ p m) (hm : Odd m) (hh : 6≤o.U.card)
    (ha : o.a=axis) (oho : ‖p‖≠1) : Witness p := by
  obtain ⟨x,hx,h⟩ := o.trichotomy hh
  obtain ⟨hu,h₁,h₂⟩ := mem_cell.mp hx
  have hv := (o.involution x hu).1
  have hr := o.reduced _ hv
  have ht := o.reduced _ hu
  rw [ha] at hr ht
  exact witness_of_template hm h₂ h₁ (o.nonzero _ hv) (o.nonzero _ hu) hr ht
    ((add_comm _ _).trans (o.sum x hu)) h
    (through_partner (roots_unit (show 0<2*m by have := o.order;omega) (o.roots hu)) oho).swap

end Witt

end Cotangent
