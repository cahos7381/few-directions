module

public import Directions.NearMinimum.TwinArc

/-!
# A tangent pair separated by r steps

The point where the tangents at 1 and exp(2πir/h) meet is the unit
bisector divided by its real part. The open arc has r-1 vertices.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Chord Apex

variable {h r k : ℕ} {x p : ℂ}

structure Short (h r : ℕ) : Prop where
  start : 0 < r
  stop : 2*r < h

def bisector (h r : ℕ) := edge (2*h)^r
def pole (h r : ℕ) := bisector h r / ((bisector h r).re : ℂ)

theorem square_edge (hh : 0 < h) : edge (2*h)^2 = edge h := by
  rw [edge,edge,←exp_natCast_mul]
  congr 1
  push_cast
  field_simp

theorem edge_pow (hh : 0 < h) (k : ℕ) : edge h ^ k ∈ roots h := by
  rw [mem_roots hh,← pow_mul,mul_comm,pow_mul,(edge_root hh).pow_eq_one,one_pow]

theorem half_angle (hh : 0 < h) : h*angle (2*h) = Real.pi := by
  unfold angle
  push_cast
  field_simp

theorem step_bisector (hh : 0 < h) : bisector h r ^2 = edge h ^ r := by
  rw [bisector,←pow_mul,mul_comm r,pow_mul,square_edge hh]

namespace Short

theorem pos (a : Short h r) : 0 < h := (Nat.zero_le _).trans_lt a.stop

theorem size (a : Short h r) : 2 < h := by have := a.stop; have := a.start; omega

theorem unit (a : Short h r) : ‖bisector h r‖ = 1 :=
  roots_unit (by have := a.pos;omega) (edge_pow (by have := a.pos;omega : 0 < 2*h) r)

theorem angle_bounds (a : Short h r) :
    0 < r*angle (2*h) ∧ r*angle (2*h) < Real.pi/2 := by
  have ha := angle_pos (j := 2*h) (by have := a.pos;omega)
  have hr : (0 : ℝ) < r := by exact_mod_cast a.start
  have hl : 2*(r : ℝ) < h := by exact_mod_cast a.stop
  exact ⟨mul_pos hr ha,by nlinarith [half_angle a.pos,mul_lt_mul_of_pos_right hl ha]⟩

theorem re_pos (a : Short h r) : 0 < (bisector h r).re := by
  rw [bisector,pow_re]
  obtain ⟨hu,hl⟩ := a.angle_bounds
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith,hl⟩

theorem re_lt (a : Short h r) : (bisector h r).re < 1 := by
  rw [bisector,pow_re]
  obtain ⟨hu,hl⟩ := a.angle_bounds
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) hu
  rwa [Real.cos_zero] at this

theorem radius (a : Short h r) : 1 < ‖pole h r‖ := by
  rw [pole,norm_div,a.unit,norm_real,Real.norm_eq_abs,abs_of_pos a.re_pos,lt_div_iff₀ a.re_pos,one_mul]
  exact a.re_lt

theorem projection (x : ℂ) (h r : ℕ) :
    (x*conj (pole h r)).re = (x*conj (bisector h r)).re / (bisector h r).re := by
  rw [pole,map_div₀,conj_ofReal,←mul_div_assoc,div_ofReal_re]

theorem first (a : Short h r) : Touch (pole h r) 1 := by
  rw [contact norm_one,projection,one_mul,conj_re,div_self a.re_pos.ne']

theorem last (a : Short h r) : Touch (pole h r) (edge h^r) := by
  rw [contact (roots_unit a.pos (edge_pow a.pos _)),projection,←step_bisector a.pos,
    sq,mul_assoc,unit_conj a.unit,mul_one,div_self a.re_pos.ne']

theorem different (a : Short h r) : 1 ≠ edge h^r :=
  Ne.symm ((edge_root a.pos).pow_ne_one_of_pos_of_lt a.start.ne' (by have := a.stop; omega))

theorem contacts (a : Short h r) : ∃ t ∈ roots h, ∃ u ∈ roots h,
    t ≠ u ∧ Touch (pole h r) t ∧ Touch (pole h r) u :=
  ⟨1,one_mem_roots a.pos,_,edge_pow a.pos _,a.different,a.first,a.last⟩

theorem arg_lt (a : Short h r) (hk : k < 2*h) :
    (bisector h r).re < (edge (2*h)^k).re ↔ k < r ∨ 2*h < k+r := by
  rw [bisector,pow_re,pow_re]
  have ha := angle_pos (j := 2*h) (by have := a.pos;omega)
  have hπ := half_angle a.pos
  have h₁ := a.angle_bounds
  have h₂ : (k : ℝ) < 2*h := by exact_mod_cast hk
  have pos : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  by_cases hb : (k : ℝ) * angle (2*h) ≤ Real.pi
  · constructor
    · intro hc
      left
      by_contra! hn
      have : (r : ℝ) ≤ k := by exact_mod_cast hn
      exact hc.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi h₁.1.le hb (by nlinarith))
    intro he
    have hlt : (k : ℝ) < r := by
      rcases he with e|e
      · exact_mod_cast e
      have he' : 2*(h : ℝ) < k+r := by exact_mod_cast e
      nlinarith [mul_lt_mul_of_pos_right he' ha]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
  rw [← Real.cos_two_pi_sub (k*angle (2*h))]
  have hk' : 0 ≤ 2*Real.pi - k*angle (2*h) := by nlinarith
  constructor
  · intro hc
    right
    by_contra! hn
    have : (k : ℝ) + r ≤ 2*h := by exact_mod_cast hn
    exact hc.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi h₁.1.le (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_right this ha.le]))
  intro he
  have hlt : 2*(h : ℝ) < k+r := by
    rcases he with e|e
    · have he' : (k : ℝ) < r := by exact_mod_cast e
      nlinarith
    exact_mod_cast e
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hk' (by linarith)
    (by nlinarith [mul_lt_mul_of_pos_right hlt ha])

end Short


namespace Short

theorem exponent_arc (a : Short h r) (hk : k < h) :
    edge h ^ k ∈ arc h (pole h r) ↔ 0 < k ∧ k < r := by
  rw [mem_arc,and_iff_right (edge_pow a.pos k),projection,lt_div_iff₀ a.re_pos,one_mul]
  have hs := a.stop
  have he : edge h ^ k = edge (2*h)^(2*k) := by rw [pow_mul,square_edge a.pos]
  rw [he]
  by_cases hl : r ≤ 2*k
  · have he' : edge (2*h)^(2*k) * conj (bisector h r) = edge (2*h)^(2*k-r) := by
      conv => lhs; lhs; arg 2; rw [←Nat.sub_add_cancel hl]
      rw [pow_add,mul_assoc,show edge (2*h)^r = bisector h r by rfl,unit_conj a.unit,mul_one]
    rw [he',a.arg_lt (by omega : 2*k-r < 2*h)]
    omega
  have he' : bisector h r * conj (edge (2*h)^(2*k)) = edge (2*h)^(r-2*k) := by
    have h0 : 0 < 2*h := by omega
    unfold bisector
    conv => lhs; lhs; arg 2; rw [←Nat.sub_add_cancel (by omega : 2*k ≤ r)]
    rw [pow_add,mul_assoc,unit_conj (roots_unit h0 (edge_pow h0 (2*k))),mul_one]
  rw [proj_swap,he',a.arg_lt (by omega : r-2*k < 2*h)]
  omega

theorem arc_eq (a : Short h r) :
    arc h (pole h r) = (Ioo 0 r).image (fun k => edge h ^ k) := by
  have : NeZero h := ⟨a.pos.ne'⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk,rfl⟩ := (edge_root a.pos).eq_pow_of_pow_eq_one
      ((mem_roots a.pos).mp (mem_arc.mp hx).1)
    exact mem_image.mpr ⟨k,mem_Ioo.mpr ((a.exponent_arc hk).mp hx),rfl⟩
  intro hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  have hk' := mem_Ioo.mp hk
  exact (a.exponent_arc (by have := a.stop;omega : k < h)).mpr hk'

theorem pieces (a : Short h r) : (arc h (pole h r)).card = r-1 := by
  have hi : Set.InjOn (fun k => edge h ^ k) (↑(Ioo 0 r) : Set ℕ) := by
    intro x hx y hy
    have h1 := (mem_Ioo.mp hx).2
    have h2 := (mem_Ioo.mp hy).2
    have := a.stop
    exact (edge_root a.pos).pow_inj (by omega) (by omega)
  rw [a.arc_eq,card_image_of_injOn hi,Nat.card_Ioo]
  omega

theorem inner (a : Short h r) (v : Valid h (pole h r)) :
    (innerPoints (config h (pole h r))).card = 2*(r-1) := by rw [v.inner_card,a.pieces]

end Short

end Twin

end Directions
