module

public import Lift30.Background.Orders.CotSigns

/-!
# Resolving the leading weights in a cotangent identity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Cot

variable {h : ℕ} {a b c d : Letter h}

def pick (i j : ℤ) (x : ℂ) := if i=j then x else 0

theorem pick_mul (i j : ℤ) (x : ℂ) : x*(if i=j then 1 else 0) = pick i j x := by
  by_cases e : i=j <;> simp [pick,e]

theorem pick_le (i j : ℤ) (x : Letter h) : ‖pick i j x.val‖ ≤ 1 := by
  unfold pick
  split <;> simp [x.unit]

theorem Circuit.leading (r : Circuit a b c d) (hi : 0 < a.wt) (hj : a.wt ≤ b.wt)
    (hk : a.wt ≤ -c.wt) (hl : -c.wt ≤ -d.wt) :
    a.val*c.val*d.val + pick b.wt a.wt (b.val*c.val*d.val) =
      pick (-c.wt) a.wt d.val + pick (-d.wt) a.wt c.val := by
  have z := r.vanishes (fun j => if j = a.wt+c.wt+d.wt then 1 else 0)
  have e1 : (b.wt+c.wt+d.wt = a.wt+c.wt+d.wt) = (b.wt = a.wt) := propext (by constructor <;> omega)
  have e2 : (c.wt = a.wt+c.wt+d.wt) = (-d.wt = a.wt) := propext (by constructor <;> omega)
  have e3 : (d.wt = a.wt+c.wt+d.wt) = (-c.wt = a.wt) := propext (by constructor <;> omega)
  simp only [weighted,e1,e2,e3,ite_true,
    ite_eq_right (by omega : 0 ≠ a.wt+c.wt+d.wt),
    ite_eq_right (by omega : a.wt ≠ a.wt+c.wt+d.wt),
    ite_eq_right (by omega : b.wt ≠ a.wt+c.wt+d.wt),
    ite_eq_right (by omega : a.wt+b.wt+c.wt ≠ a.wt+c.wt+d.wt),
    ite_eq_right (by omega : a.wt+b.wt+d.wt ≠ a.wt+c.wt+d.wt),
    ite_eq_right (by omega : a.wt+b.wt+c.wt+d.wt ≠ a.wt+c.wt+d.wt),pick_mul,
    mul_one,mul_zero,sub_zero,add_zero] at z
  linear_combination z

theorem Circuit.next_weight (r : Circuit a b c d) (hi : 0 < a.wt) (hj : a.wt ≤ b.wt)
    (hk : a.wt ≤ -c.wt) (hl : -c.wt ≤ -d.wt) :
    pick (-c.wt-d.wt) (2*a.wt) 2 - pick (-d.wt) (2*a.wt) c.val -
    pick (-c.wt) (2*a.wt) d.val + pick b.wt (2*a.wt) (b.val*c.val*d.val) -
    pick b.wt a.wt (2*a.val*b.val*c.val*d.val) = 0 := by
  have z := r.vanishes (fun j => if j = 2*a.wt+c.wt+d.wt then 1 else 0)
  have e1 : (b.wt+c.wt+d.wt = 2*a.wt+c.wt+d.wt) = (b.wt = 2*a.wt) :=
    propext (by constructor <;> omega)
  have e2 : (c.wt = 2*a.wt+c.wt+d.wt) = (-d.wt = 2*a.wt) := propext (by constructor <;> omega)
  have e3 : (d.wt = 2*a.wt+c.wt+d.wt) = (-c.wt = 2*a.wt) := propext (by constructor <;> omega)
  have e4 : (0 = 2*a.wt+c.wt+d.wt) = (-c.wt-d.wt = 2*a.wt) := propext (by constructor <;> omega)
  have e5 : (a.wt+b.wt+c.wt+d.wt = 2*a.wt+c.wt+d.wt) = (b.wt = a.wt) :=
    propext (by constructor <;> omega)
  simpa only [weighted,e1,e2,e3,e4,e5,
    ite_eq_right (by omega : a.wt ≠ 2*a.wt+c.wt+d.wt),
    ite_eq_right (by omega : b.wt ≠ 2*a.wt+c.wt+d.wt),
    ite_eq_right (by omega : a.wt+b.wt+c.wt ≠ 2*a.wt+c.wt+d.wt),
    ite_eq_right (by omega : a.wt+b.wt+d.wt ≠ 2*a.wt+c.wt+d.wt),
    ite_eq_right (by omega : a.wt+c.wt+d.wt ≠ 2*a.wt+c.wt+d.wt),
    pick_mul,mul_zero,sub_zero,add_zero] using z


theorem twice_norm (a b c d : Letter h) : ‖2*a.val*b.val*c.val*d.val‖ = 2 := by
  simp [a.unit,b.unit,c.unit,d.unit]

theorem both_full {x y w : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hw : ‖w‖ = 1)
    (he : x+y = 2*w) : x = w ∧ y = w := by
  have h₁ := (abs_le.mp (abs_re_le_norm (x*conj w))).2
  have h₂ := (abs_le.mp (abs_re_le_norm (y*conj w))).2
  rw [norm_mul,norm_conj,hw,mul_one] at h₁ h₂
  have hxy : x*conj w + y*conj w = 2 := by rw [← add_mul,he,mul_assoc,unit_conj hw,mul_one]
  have hr := congrArg Complex.re hxy
  rw [add_re,show (2 : ℂ).re = 2 by norm_num] at hr
  have hu : ‖x‖ = 1 := by linarith
  have hv : ‖y‖ = 1 := by linarith
  exact ⟨by by_contra e; linarith [Moving.dot_lt hu hw e],
    by by_contra e; linarith [Moving.dot_lt hv hw e]⟩

theorem Circuit.pair (r : Circuit a b c d) (hi : 0 < a.wt) (hj : b.wt = a.wt)
    (hk : a.wt < -c.wt) (hl : -c.wt ≤ -d.wt) : False := by
  have z := r.leading hi hj.ge hk.le hl
  have z' := r.next_weight hi hj.ge hk.le hl
  rw [pick,ite_eq_left hj,pick,ite_eq_right (by omega : -c.wt ≠ a.wt),
    pick,ite_eq_right (by omega : -d.wt ≠ a.wt),add_zero] at z
  have he : b.val = -a.val := by
    apply mul_right_cancel₀ (mul_ne_zero c.nz d.nz)
    linear_combination z
  simp only [pick,ite_eq_right (by omega : -c.wt-d.wt ≠ 2*a.wt),
    ite_eq_right (by omega : b.wt ≠ 2*a.wt),ite_eq_left hj,add_zero] at z'
  let w := -(a.val*b.val*c.val*d.val)
  have hw : ‖w‖ = 1 := by simp [w,a.unit,b.unit,c.unit,d.unit]
  have hr : pick (-d.wt) (2*a.wt) c.val + pick (-c.wt) (2*a.wt) d.val = 2*w := by
    unfold w pick
    linear_combination -z'
  obtain ⟨h₁,h₂⟩ := both_full (pick_le _ _ c) (pick_le _ _ d) hw hr
  have hc : c.val = w := by
    unfold pick at h₁;split at h₁
    · exact h₁
    exact (unit_ne hw h₁.symm).elim
  have hd : d.val = w := by
    unfold pick at h₂;split at h₂
    · exact h₂
    exact (unit_ne hw h₂.symm).elim
  have hw' : a.val^2*w = 1 := by
    have hh : w = -(a.val*b.val*c.val*d.val) := rfl
    rw [he,hc,hd] at hh
    apply mul_right_cancel₀ (unit_ne hw)
    linear_combination -hh
  have hh : w^h = 1 := by
    have := congrArg (· ^ h) hw'
    simpa only [mul_pow,←pow_mul,a.root,one_mul,one_pow] using this
  exact r.distinct (a.val^2) (Or.inr rfl) (Or.inr (by rw [he,neg_sq]))
    (Or.inl (by rw [hc,hh])) (Or.inl (by rw [hd,hh]))


theorem Circuit.all_equal (r : Circuit a b c d) (hi : 0 < a.wt) (hj : b.wt = a.wt)
    (hk : -c.wt = a.wt) (hl : -d.wt = a.wt) : False := by
  have z := r.leading hi hj.ge hk.ge (by omega)
  have z' := r.next_weight hi hj.ge hk.ge (by omega)
  simp only [pick,ite_eq_left hj,ite_eq_left hk,ite_eq_left hl] at z
  simp only [pick,ite_eq_left (by omega : -c.wt-d.wt = 2*a.wt),
    ite_eq_right (by omega : -d.wt ≠ 2*a.wt),ite_eq_right (by omega : -c.wt ≠ 2*a.wt),
    ite_eq_right (by omega : b.wt ≠ 2*a.wt),ite_eq_left hj] at z'
  have e : (a.val*c.val-1)*(a.val*d.val-1) = 0 := by
    linear_combination a.val*z + z'/2
  exact (mul_ne_zero (sub_ne_zero.mpr r.free.2.1) (sub_ne_zero.mpr r.free.2.2.1)) e

theorem Circuit.three (r : Circuit a b c d) (hi : 0 < a.wt) (hj : b.wt = a.wt)
    (hk : -c.wt = a.wt) (hl : a.wt < -d.wt) : False := by
  have z := r.next_weight hi hj.ge hk.ge (by omega)
  simp only [pick,ite_eq_right (by omega : -c.wt-d.wt ≠ 2*a.wt),
    ite_eq_right (by omega : -c.wt ≠ 2*a.wt),ite_eq_right (by omega : b.wt ≠ 2*a.wt),
    ite_eq_left hj] at z
  have e : pick (-d.wt) (2*a.wt) c.val = -(2*a.val*b.val*c.val*d.val) := by
    unfold pick
    linear_combination -z
  have u := pick_le (-d.wt) (2*a.wt) c
  rw [e,norm_neg,twice_norm] at u
  norm_num at u

theorem Circuit.larger (r : Circuit a b c d) (hi : 0 < a.wt) (hj : a.wt < b.wt)
    (hk : a.wt ≤ -c.wt) (hl : -c.wt ≤ -d.wt) : False := by
  have z := r.leading hi hj.le hk hl
  simp only [pick,ite_eq_right hj.ne',add_zero] at z
  by_cases hd : -d.wt = a.wt
  · have e := r.next_weight hi hj.le hk hl
    simp only [pick,ite_eq_left (by omega : -c.wt-d.wt = 2*a.wt),
      ite_eq_right (by omega : -d.wt ≠ 2*a.wt),ite_eq_right (by omega : -c.wt ≠ 2*a.wt),
      ite_eq_right hj.ne',sub_zero] at e
    split at e
    · have he : b.val*c.val*d.val = -2 := by linear_combination e
      have hu := congrArg norm he
      simp [b.unit,c.unit,d.unit] at hu
    norm_num at e
  rw [ite_eq_right hd,add_zero] at z
  split at z
  · apply r.free.2.1
    apply mul_right_cancel₀ d.nz
    rw [z,one_mul]
  exact mul_ne_zero (mul_ne_zero a.nz c.nz) d.nz z

theorem Circuit.impossible (r : Circuit a b c d) : False := by
  obtain ⟨x,y,z,w,s,hi,hj,hk,hl⟩ := r.prepared
  rcases hj.eq_or_lt with hj|hj
  · rcases hk.eq_or_lt with hk|hk
    · rcases hl.eq_or_lt with hl|hl
      · exact s.all_equal hi hj.symm hk.symm (by omega)
      exact s.three hi hj.symm hk.symm (by omega)
    exact s.pair hi hj.symm hk hl
  exact s.larger hi hj hk hl

end Cot

end Directions
