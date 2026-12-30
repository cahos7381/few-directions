/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.Chord
public import Cotangent.Divisibility

/-!
# The right angle forced by two tangents and an ordinary secant
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

namespace Chord

variable {n : ℕ} {t u v x y p : ℂ}

def Touch (p t : ℂ) : Prop := p + t*t*conj p = t+t

theorem Touch.polar (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u) :
    (t+u)*conj p = 2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  unfold Touch at *
  linear_combination ht-hu

theorem Touch.centre_eq (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u) :
    (t+u)*p = 2*(t*u) := by
  have he := ht.polar hu hn
  unfold Touch at ht
  linear_combination (t+u)*ht - t^2*he

theorem Touch.not_opposite (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u) : t ≠ -u := by
  intro e
  have := ht.polar hu hn
  rw [e,neg_add_cancel,zero_mul] at this
  norm_num at this

theorem Touch.secant_eq (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u)
    (hx : Through p x y) : (t+u)*(x+y) = 2*(t*u+x*y) := by
  unfold Through at hx
  linear_combination ht.centre_eq hu hn + x*y*ht.polar hu hn - (t+u)*hx

theorem orthogonal (hp : 0 < n) (ht : t ∈ roots n) (hu : u ∈ roots n)
    (hx : x ∈ roots n) (hy : y ∈ roots n) (hne : t ≠ u) (hneg : t ≠ -u)
    (hxy : x ≠ y) (hop : x ≠ -y) (he : (t+u)*(x+y) = 2*(t*u+x*y)) :
    t^2 + u^2 = 0 := by
  have hu0 := unit_ne (roots_unit hp hu)
  have hy0 := unit_ne (roots_unit hp hy)
  have ratio (a b : ℂ) (ha : a ∈ roots n) (hb : b ∈ roots n) :
      (a/b)^n = 1 := by rw [div_pow,(mem_roots hp).mp ha,(mem_roots hp).mp hb,div_one]
  have hn : (x/y)^2 ≠ 1 := by
    rw [ne_eq,div_pow,div_eq_iff (pow_ne_zero _ hy0),one_mul,sq_eq_sq_iff_eq_or_eq_neg]
    exact not_or.mpr ⟨hxy,hop⟩
  have hi : IsIntegral ℤ ((u*y+t*x-(t*u+x*y))/(u*y)) := by
    rw [div_eq_mul_inv]
    have int (a : ℂ) (ha : a ∈ roots n) := integral_root hp ((mem_roots hp).mp ha)
    exact (((int _ (mul_mem_roots hp hu hy)).add (int _ (mul_mem_roots hp ht hx))).sub
      ((int _ (mul_mem_roots hp ht hu)).add (int _ (mul_mem_roots hp hx hy)))).mul
      (int _ (inv_mem_roots hp (mul_mem_roots hp hu hy)))
  have heq : (t/u)^4 = 1 := by
    apply fourth_of_integral hp (ratio _ _ ht hu) (ratio _ _ hx hy) hn hi
    field_simp
    linear_combination -he
  have hh : (t^2)^2 = (u^2)^2 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ hu0),one_mul] at heq
    rw [← pow_mul,← pow_mul]
    exact heq
  exact eq_neg_iff_add_eq_zero.mp ((sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left
    (fun e => (not_or.mpr ⟨hne,hneg⟩) (sq_eq_sq_iff_eq_or_eq_neg.mp e)))

theorem Touch.dichotomy (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u)
    (hs : Through p x y) (hne : x ≠ y) (hp : 0 < n)
    (hat : t ∈ roots n) (hau : u ∈ roots n) (hax : x ∈ roots n) (hay : y ∈ roots n) :
    x = -y ∨ (t^2 + u^2 = 0 ∧ x^2 + y^2 = 0) := by
  by_cases h : x = -y
  · exact Or.inl h
  have he := ht.secant_eq hu hn hs
  have hneg := ht.not_opposite hu hn
  exact Or.inr ⟨orthogonal hp hat hau hax hay hn hneg hne h he,
    orthogonal hp hax hay hat hau hne h hn hneg (by rw [mul_comm (x+y),add_comm (x*y),he])⟩

end Chord

namespace Twin
open Chord

variable {p x u : ℂ} {h : ℕ}

theorem third_dvd (hh : 0 < h) (he : Even h) (hx : x ∈ roots h)
    (hr : x^2-x+1 = 0) : 3 ∣ h := by
  have hn : -x ≠ 1 := by
    intro e
    have hx' : x = -1 := by linear_combination -e
    rw [hx'] at hr
    norm_num at hr
  have hz : (-x)^3 = 1 := by linear_combination -(x+1)*hr
  have ha : (-x)^h = 1 := by rw [he.neg_pow,←mem_roots hh];exact hx
  have hb : (-x)^(h%3) = 1 := by
    conv at ha => lhs; arg 2; rw [← Nat.mod_add_div h 3]
    rwa [pow_add,pow_mul,hz,one_pow,mul_one] at ha
  have : h%3 < 3 := Nat.mod_lt _ (by decide)
  rcases (show h%3 = 0 ∨ h%3 = 1 ∨ h%3 = 2 by omega) with e|e|e
  · exact Nat.dvd_of_mod_eq_zero e
  · exact (hn (by rwa [e,pow_one] at hb)).elim
  rw [e] at hb
  exact (hn (by rw [show 3 = 2+1 by rfl,pow_succ,hb,one_mul] at hz;exact hz)).elim

theorem quarter_secant (hu : u^2 = -1) (ht : Touch p 1) (ht' : Touch p u)
    (hne : 1 ≠ u) :
    Through p x (u*x) ↔ x^2-x+1 = 0 := by
  have hu0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  constructor
  · intro h
    have e := ht.secant_eq ht' hne h
    apply mul_left_cancel₀ (show (2:ℂ)*u ≠ 0 by exact mul_ne_zero (by norm_num) hu0)
    linear_combination x*hu-e
  intro hx
  have h0 : 1+u ≠ 0 := mt add_eq_zero_iff_eq_neg.mp (ht.not_opposite ht' hne)
  unfold Through
  apply mul_left_cancel₀ h0
  linear_combination ht.centre_eq ht' hne + x*(u*x)*ht.polar ht' hne + 2*u*hx - x*hu

end Twin

end Cotangent
