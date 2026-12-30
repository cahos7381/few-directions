/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenEight

/-!
# Exact attainment at order forty-two and the six-point-column classification
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

open Ten

variable {m : ℕ} {ω t z x s₀ t₀ : ℂ} {F : Form}

namespace Shape
variable (s : Shape m ω t)
include s

theorem seventh_pair (he : t=ω*z) (hz : z^7=1) :
    (pole ω t).Holds (-(ω/z^2)) (-(ω*z^4)) := by
  have hu := (s.order_seven he hz).1
  have hn := hu.ne_zero (by decide)
  have h : seven z=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hu.ne_one (by decide)))
    unfold seven
    linear_combination hz
  rw [pole,ray_iff]
  apply mul_left_cancel₀ hn
  rw [mul_add z,←mul_assoc z,mul_right_comm z _ (conj _),s.numerator he,s.denominator he]
  unfold poleNum poleDen
  unfold seven at h
  field_simp
  linear_combination ω*h+(ω^2*z^5+ω^2*z^4-ω*z^5-ω*z^4-z^3)*cube_sum s.cube

theorem full_ten (he : t=ω*z) (hz : z^7=1) :
    AxisFree (pole ω t) ∧ (dom (pole ω t) (2*m)).card=10 ∧ (torsion (pole ω t)).ncard=10 := by
  have hu := (s.order_seven he hz).1
  have h₉ : z^9≠1 := fun h => by have := hu.dvd_of_pow_eq_one _ h; revert this;decide
  have h₅ : z^5≠1 := hu.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have ha := s.axis_free he h₉ h₅
  have hv : z^m=1 := by have := s.phase;rw [he,mul_pow,s.power,one_mul] at this;exact this
  have hx : (-(ω/z^2))^m= -1 := by
    rw [s.odd.neg_pow,div_pow,s.power,←pow_mul,mul_comm (2:ℕ),pow_mul,hv,one_pow,div_one]
  have hy : (-(ω*z^4))^m= -1 := by
    rw [s.odd.neg_pow,mul_pow,s.power,←pow_mul,mul_comm (4:ℕ),pow_mul,hv,one_pow,mul_one]
  have hn : -(ω/z^2)≠ -(ω*z^4) := by
    intro h
    have h₁ := (div_eq_iff (pow_ne_zero _ (hu.ne_zero (by decide)))).mp (neg_injective h)
    apply hu.pow_ne_one_of_pos_of_lt (by decide : (6:ℕ)≠0) (by decide)
    apply mul_left_cancel₀ s.nw
    rw [mul_one,show (6:ℕ)=4+2 by decide,pow_add,←mul_assoc]
    exact h₁.symm
  have h := s.seventh_pair he hz
  have hd := cell_pair s.pos s.proper (Or.inr rfl : Sign (-1)) (Or.inr rfl : Sign (-1))
    hx hy h hy hx (ray_symm h) hn
  have hp := s.positive_four he h₉
  have hk := Set.ncard_le_ncard (dom_subset (pole ω t) s.twopos) (torsion_finite s.proper s.mixed)
  rw [Set.ncard_coe_finset] at hk
  have hb := ha.bound s.proper s.mixed
  have hs := cell_total s.odd s.proper s.mixed hp
  have hv := s.extra_pairs
  exact ⟨ha,by omega,by omega⟩

theorem phase_of_axis (hx : AxisFree (pole ω t)) (hc : 8<(dom (pole ω t) (2*m)).card)
    (hp : 4≤(squareCell m (pole ω t) 1 1).card) :
    t^7=ω ∧ IsPrimitiveRoot t 21 ∧ (torsion (pole ω t)).ncard=10 := by
  have he : t=ω*(t/ω) := (mul_div_cancel₀ _ s.nw).symm
  have h₇ := s.seventh_phase he hx hc hp
  exact ⟨(s.order_seven he h₇).2.1,(s.order_seven he h₇).2.2,(s.full_ten he h₇).2.2⟩

end Shape

theorem Ten.six_class (hm : Odd m) (hf : F.Proper) (hg : F.Mixed) (ha : AxisFree F)
    (hc : 8<(dom F (2*m)).card) (hs : Sign s₀) (ht : Sign t₀)
    (hp : (squareCell m F s₀ t₀).card=4) (hq : (squareCell m F (-s₀) t₀).card=2) :
    42∣2*m ∧ (torsion F).ncard=10 ∧
      ∃ u : ℂ,IsPrimitiveRoot u 21 ∧ Nonempty (Relation (2*m) F (pole (u^7) u)) := by
  have hh : 0<2*m := Nat.mul_pos (by decide) (positive hm)
  obtain ⟨G,U,e,f,⟨q⟩,d⟩ := normalized hm hf hg (ha _ hh) hs ht hp hq
  obtain ⟨ω,x,s,_,⟨r⟩,h₄⟩ := d.reduce
  let p := q.trans r hh
  have hu := ha.transport p hh
  rw [p.card hh] at hc
  obtain ⟨hω,hx,h₁₀⟩ := s.phase_of_axis hu hc h₄
  refine ⟨Nat.mul_dvd_mul_left 2 (hx.dvd_of_pow_eq_one _ s.phase),?_,x^2,hx,?_⟩
  · rw [global_congr p hh hf hg s.proper s.mixed,h₁₀]
  rw [hω]
  exact ⟨p⟩

theorem Ten.twenty_one (hu : IsPrimitiveRoot t 21) :
    AxisFree (pole (t^7) t) ∧ (dom (pole (t^7) t) 42).card=10 ∧ (torsion (pole (t^7) t)).ncard=10 := by
  have h₀ : Shape 21 (t^7) t := ⟨by decide,hu.pow_of_dvd (by decide : (7:ℕ)≠0) (by decide : 7∣21),
    by rw [←pow_mul,mul_comm,pow_mul,hu.pow_eq_one,one_pow],hu.pow_eq_one,
    hu.pow_ne_one_of_pos_of_lt (by decide) (by decide)⟩
  apply h₀.full_ten (z:=t^15)
  · rw [←pow_add,show (7:ℕ)+15=21+1 by decide,pow_add,hu.pow_eq_one,one_mul,pow_one]
  rw [←pow_mul,show (15:ℕ)*7=21*5 by decide,pow_mul,hu.pow_eq_one,one_pow]

end Panel
end Fu

end Directions.BandGap.Lift
