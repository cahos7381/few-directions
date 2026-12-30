module

public import Lift30.Background.Orders.Cotangent

/-!
# A nonconstant four-term identity has two positive and two negative weights
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Cot

variable {h : ℕ} {a b c d : Letter h}

def frac (x : ℂ) := (1+x)/(1-x)
def first (a : Letter h) := if a.wt = 0 then a.val else 0

theorem frac_real (a : Letter h) : (frac a.val).re = 0 := by
  have h := unit_conj a.unit
  have ha := sub_ne_zero.mpr a.ne.symm
  have hc : 1-conj a.val ≠ 0 := by
    rw [← map_one (starRingEnd ℂ),←map_sub]
    exact (map_ne_zero _).mpr ha
  have he : frac a.val + conj (frac a.val) = 0 := by
    rw [frac,map_div₀,map_add,map_sub,map_one]
    field_simp
    linear_combination -2*h
  have := congrArg Complex.re he
  rw [add_re,conj_re,zero_re] at this
  linarith

theorem first_val (a : Letter h) : first a ≠ 1 ∧ 0 ≤ (frac (first a)).re ∧
    ((frac (first a)).re = 0 → a.wt = 0) := by
  unfold first
  split
  next h => exact ⟨a.ne,(frac_real a).ge,fun _ => h⟩
  norm_num [frac]

theorem at_zero (r : Circuit a b c d)
    (ha : 0 ≤ a.wt) (hb : 0 ≤ b.wt) (hc : 0 ≤ c.wt) (hd : 0 ≤ d.wt) : False := by
  have e : rel (first a) (first b) (first c) (first d) = 0 := by
    have v := r.vanishes (fun i => if i = 0 then 1 else 0)
    have h : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → (x+y=0 ↔ x=0 ∧ y=0) := by intros;omega
    simp only [weighted,h _ _ (add_nonneg (add_nonneg ha hb) hc) hd,
      h _ _ (add_nonneg ha hb) hc,h _ _ (add_nonneg ha hb) hd,h _ _ (add_nonneg ha hc) hd,
      h _ _ (add_nonneg hb hc) hd,h _ _ ha hb,h _ _ ha hc,h _ _ hb hc,ite_true] at v
    unfold rel first
    split_ifs with h₁ h₂ h₃ h₄ <;> simp_all only [and_true,and_false,
      ite_true,ite_false,mul_one,mul_zero,zero_mul]
  obtain ⟨ha',ha₁,ha₂⟩ := first_val a
  obtain ⟨hb',hb₁,hb₂⟩ := first_val b
  obtain ⟨hc',hc₁,hc₂⟩ := first_val c
  obtain ⟨hd',hd₁,hd₂⟩ := first_val d
  have h : frac (first a)+frac (first b)+frac (first c)+frac (first d) = 0 :=
    (fractions ha' hb' hc' hd').mp e
  have z := congrArg Complex.re h
  simp only [add_re,zero_re] at z
  rcases r.motion with n|n|n|n
  · exact n (ha₂ (by linarith))
  · exact n (hb₂ (by linarith))
  · exact n (hc₂ (by linarith))
  exact n (hd₂ (by linarith))


theorem single_sign (r : Circuit a b c d)
    (ha : a.wt < 0) (hb : 0 ≤ b.wt) (hc : 0 ≤ c.wt) (hd : 0 < d.wt) : False := by
  have z := r.vanishes (fun i => if i = a.wt then 1 else 0)
  simp only [weighted,ite_eq_right (by omega : 0 ≠ a.wt),
    ite_eq_right (by omega : b.wt ≠ a.wt),ite_eq_right (by omega : c.wt ≠ a.wt),
    ite_eq_right (by omega : d.wt ≠ a.wt),ite_eq_right (by omega : a.wt+b.wt+d.wt ≠ a.wt),
    ite_eq_right (by omega : a.wt+c.wt+d.wt ≠ a.wt),ite_eq_right (by omega : b.wt+c.wt+d.wt ≠ a.wt),
    ite_eq_right (by omega : a.wt+b.wt+c.wt+d.wt ≠ a.wt),ite_true,mul_zero,mul_one,
    sub_zero,zero_sub,add_zero] at z
  split at z
  · apply r.free.2.2.2.1
    apply mul_left_cancel₀ a.nz
    linear_combination z
  exact a.nz (by linear_combination -z)

theorem Circuit.signs (r : Circuit a b c d) (hab : a.wt ≤ b.wt) (hbc : b.wt ≤ c.wt)
    (hcd : c.wt ≤ d.wt) : b.wt < 0 ∧ 0 < c.wt := by
  have ha : a.wt < 0 := lt_of_not_ge fun e => at_zero r e (by omega) (by omega) (by omega)
  have hd : 0 < d.wt := by
    by_contra! h
    apply at_zero r.rev <;> simp only [Letter.rev] <;> omega
  constructor
  · exact lt_of_not_ge fun e => single_sign r ha e (by omega) hd
  by_contra! h
  apply single_sign r.rev.mid.swap.last.mid.swap.last <;> simp only [Letter.rev] <;> omega

theorem Circuit.prepared (r : Circuit a b c d) :
    ∃ x y z w : Letter h, Circuit x y z w ∧ 0 < x.wt ∧ x.wt ≤ y.wt ∧
      x.wt ≤ -z.wt ∧ -z.wt ≤ -w.wt := by
  obtain ⟨x,y,z,w,r,h₁,h₂,h₃⟩ := r.ordered
  obtain ⟨hn,hp⟩ := r.signs h₁ h₂ h₃
  rcases le_total z.wt (-y.wt) with hm|hm
  · exact ⟨_,_,_,_,r.mid.swap.last.mid.last,hp,h₃,hm,by omega⟩
  refine ⟨_,_,_,_,r.rev.swap,?_,?_,?_,?_⟩ <;> simp only [Letter.rev] <;> omega

end Cot

end Directions
