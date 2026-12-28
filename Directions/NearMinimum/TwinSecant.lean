module

public import Directions.NearMinimum.TwinNormal

/-!
# The exceptional right angle

For an odd step in an even polygon the polar axis misses every
vertex. A secant with two distinct vertices can occur precisely
for a quarter turn in a polygon whose order is divisible by three.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Chord Apex

variable {h r : ℕ} {p x y u : ℂ}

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

theorem sixth_root (hh : 0 < h) (he : Even h) (hd : 3 ∣ h) :
    ∃ x ∈ roots h, x^2-x+1 = 0 := by
  let g := edge 3
  have hg : g^3 = 1 := (edge_root (by decide : 0 < 3)).pow_eq_one
  have hn : g ≠ 1 := by
    simpa only [pow_one] using (edge_root (by decide : 0 < 3)).pow_ne_one_of_pos_of_lt
      (by decide : (1 : ℕ) ≠ 0) (by decide)
  refine ⟨-g,(mem_roots hh).mpr ?_,?_⟩
  · rw [he.neg_pow]
    obtain ⟨j,rfl⟩ := hd
    rw [pow_mul,hg,one_pow]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination hg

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

theorem quarter_order (a : Short h r) : (edge h^r)^2 = -1 ↔ h = 4*r := by
  have hz := edge_root a.pos
  have hl := a.stop
  have hlt : 2*r < h := hl
  have hn : (edge h^r)^2 ≠ 1 := by
    rw [←pow_mul,mul_comm r]
    exact hz.pow_ne_one_of_pos_of_lt (by have := a.start; omega) hlt
  have he : ((edge h^r)^2)^2 = 1 ↔ h = 4*r := by
    rw [←pow_mul,←pow_mul,show r*(2*2) = 4*r by omega,hz.pow_eq_one_iff_dvd]
    constructor
    · rintro ⟨k,hk⟩
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with e|e|e
      · rw [e,mul_zero] at hk;have := a.start;omega
      · rw [e,mul_one] at hk;omega
      have := Nat.mul_le_mul_left h e
      omega
    exact fun e => dvd_of_eq e
  refine ⟨fun h => he.mp (by rw [h];norm_num),fun h => ?_⟩
  have hs := he.mpr h
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (one_pow 2).symm)).resolve_left hn

theorem no_axis_square (hh : 0 < h) (he : Even h) (ho : Odd r) (hx : x ∈ roots h) :
    x^2 ≠ edge h^r := by
  obtain ⟨j,hj⟩ := he
  have hj' : h = 2*j := by omega
  intro e
  have hz : (edge h^r)^j = 1 := by rw [←e,←pow_mul,←hj',←mem_roots hh];exact hx
  have hd := ((edge_root hh).pow_eq_one_iff_dvd (r*j)).mp (by rwa [pow_mul])
  rw [hj'] at hd
  obtain ⟨k,hk⟩ := hd
  have h' : r = 2*k := Nat.eq_of_mul_eq_mul_right (show 0 < j by omega)
    (by rw [hk];ring)
  exact (Nat.not_even_iff_odd.mpr ho) ⟨k,by omega⟩

theorem no_secant (a : Short h r) (he : Even h) (ho : Odd r) (hd : h = 4*r → ¬3 ∣ h)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hne : x ≠ y)
    (hc : Through (pole h r) x y) : False := by
  have hu := edge_pow a.pos r
  rcases a.first.dichotomy a.last a.different hc hne a.pos (one_mem_roots a.pos)
      hu hx hy with e | ⟨ht,horth⟩
  · have hh := a.first.axis a.last a.different (x := x) (by rwa [show -x = y by rw [e,neg_neg]])
    rw [one_mul] at hh
    exact no_axis_square a.pos he ho hx hh
  have hq : (edge h^r)^2 = -1 := by rw [one_pow] at ht;linear_combination ht
  have hy' : y^2 = (edge h^r*x)^2 := by rw [mul_pow,hq];linear_combination horth
  apply hd ((quarter_order a).mp hq)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy' with e|e
  · exact third_dvd a.pos he hx ((quarter_secant hq a.first a.last a.different).mp (by rwa [←e]))
  have heq : edge h^r*y = x := by rw [e,mul_neg,←mul_assoc,←sq,hq,neg_one_mul,neg_neg]
  exact third_dvd a.pos he hy ((quarter_secant hq a.first a.last a.different).mp (by rw [heq]; exact hc.swap))

theorem Short.avoid (a : Short h r) (v : Valid h (pole h r)) (hq : h = 4*r) : ¬3 ∣ h := by
  intro hd
  obtain ⟨x,hx,he⟩ := sixth_root a.pos v.even hd
  have hc := (quarter_secant ((quarter_order a).mpr hq) a.first a.last a.different).mpr he
  have hy := mul_mem_roots a.pos (edge_pow a.pos r) hx
  exact hc.forbidden v.general pos_mem (sub hx) (sub hy) (roots_unit a.pos hx)
    (roots_unit a.pos hy) v.off (fun e => a.different (mul_right_cancel₀
      (unit_ne (roots_unit a.pos hx)) ((one_mul x).trans e)))

end Twin

end Directions
