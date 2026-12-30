/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenGlobal

/-!
# The extra negative pair and the order twenty-one parameter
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

variable {m : ℕ} {ω t z x : ℂ}

namespace Shape
variable (s : Shape m ω t)
include s

theorem some_lower (ha : Alone (2*m) (pole ω t)) (hc : 8<(dom (pole ω t) (2*m)).card)
    (hp : 4≤(squareCell m (pole ω t) 1 1).card) :
    ∃ x y : ℂ,x^m= -1 ∧ y^m= -1 ∧ (pole ω t).Holds x y := by
  obtain ⟨G,d⟩ := (graph_sample (h:=2*m) s.proper s.mixed).chart s.odd (by omega)
  have hv := six_max d (Or.inl rfl : Sign 1) ha
  have hh := cut s.pos d.hy
  have h₁ := d.split 1
  have h₂ := d.split (-1)
  obtain ⟨σ,hσ⟩ := power_galois s.twopos (twice_coprime s.odd)
  have hw : (squareCell m (pole ω t) 1 (-1)).card ≤
      (squareCell m (pole ω t) (-1) 1).card := by
    rw [s.pole_cell ha,s.pole_cell ha]
    exact swap_sector (s.plane hσ) s.regular 1 (-1)
  have h₃ : 0<(squareCell m (pole ω t) (-1) (-1)).card := by
    unfold squareCell at *
    omega
  obtain ⟨x,hx⟩ := card_pos.mp h₃
  obtain ⟨hu,hx,hy⟩ := mem_cell.mp hx
  exact ⟨x,_,hx,hy,d.holds x hu⟩

theorem fifth_bad (he : t=ω*z) (h₅ : z^5=1) (ha : AxisFree (pole ω t)) : False := by
  have h : t^5=ω^2 := by
    rw [he,mul_pow,h₅,mul_one,show 5=3+2 by decide,pow_add,s.third,one_mul]
  have hn : t^15=1 := by rw [show 15=5*3 by decide,pow_mul,h,←pow_mul,mul_comm,pow_mul,s.third,one_pow]
  have h₁ : (t^8)^2=t := by rw [←pow_mul,show (8:ℕ)*2=15+1 by decide,pow_add,hn,one_mul,pow_one]
  have h₂ : (t^8)^5=ω := by rw [←pow_mul,mul_comm,pow_mul,h,←pow_mul,
    show (2:ℕ)*8=3*5+1 by decide,pow_add,pow_mul,s.third,one_pow,one_mul,pow_one]
  have hx : IsPrimitiveRoot (t^8) 15 := by
    have hh : (t^8)^15=1 := by rw [←pow_mul,mul_comm,pow_mul,hn,one_pow]
    have ht : (t^8)^3≠1 := by intro ht;apply s.off;rw [←h₁,←pow_mul,mul_comm,pow_mul,ht,one_pow]
    have hq : (t^8)^5≠1 := by rw [h₂];exact s.cube.ne_one (by decide)
    apply IsPrimitiveRoot.iff_orderOf.mpr
    have hu := orderOf_dvd_of_pow_eq_one hh
    have hv := pow_orderOf_eq_one (t^8)
    have hw := Nat.le_of_dvd (by decide) hu
    generalize orderOf (t^8)=j at *
    interval_cases j <;> first | rfl | exact (ht hv).elim | exact (hq hv).elim |
      (rw [pow_one] at hv;exact (hq (by rw [hv,one_pow])).elim) | (revert hu;decide)
  obtain ⟨w,hw,hw'⟩ := lift_phase hx
  have hs : Shape m ω ((t^8)^2) := by rwa [h₁]
  obtain ⟨q⟩ := model_relation hs hw hw' h₂
  have ha' : AxisFree (pole ω ((t^8)^2)) := by rwa [h₁]
  exact model_anti hw (dvd_refl 60) (ha'.transport q s.twopos 60 (by decide))

theorem seventh_phase (he : t=ω*z) (ha : AxisFree (pole ω t))
    (hc : 8<(dom (pole ω t) (2*m)).card) (hp : 4≤(squareCell m (pole ω t) 1 1).card) :
    z^7=1 := by
  obtain ⟨x,y,hx,hy,h⟩ := s.some_lower (ha _ s.twopos) hc hp
  exact (s.lower he hx hy h).resolve_left (fun h' => s.fifth_bad he h' ha)

theorem order_seven (he : t=ω*z) (hz : z^7=1) :
    IsPrimitiveRoot z 7 ∧ t^7=ω ∧ IsPrimitiveRoot t 21 := by
  have hn : z≠1 := by
    intro h
    apply s.off
    rw [he,h,mul_one,s.third]
  have h₇ : t^7=ω := by
    rw [he,mul_pow,hz,mul_one,show 7=3*2+1 by decide,pow_add,pow_mul,s.third,one_pow,one_mul,pow_one]
  have hu : IsPrimitiveRoot z 7 := IsPrimitiveRoot.iff_orderOf.mpr (by
    have ha := orderOf_dvd_of_pow_eq_one hz
    have hb := pow_orderOf_eq_one z
    have hc := Nat.le_of_dvd (by decide) ha
    generalize orderOf z=k at *
    interval_cases k <;> first | rfl | exact (hn (by simpa using hb)).elim | (revert ha;decide))
  refine ⟨hu,h₇,IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  have hv : t^21=1 := by rw [show 21=7*3 by decide,pow_mul,h₇,s.third]
  have hw : t^7≠1 := by rw [h₇];exact s.cube.ne_one (by decide)
  have hd := orderOf_dvd_of_pow_eq_one hv
  have hh := pow_orderOf_eq_one t
  have hl := Nat.le_of_dvd (by decide) hd
  generalize orderOf t=k at *
  interval_cases k <;> first | rfl | exact (s.off hh).elim | exact (hw hh).elim |
    (rw [pow_one] at hh;exact (hw (by rw [hh,one_pow])).elim) | (revert hd;decide)

end Shape
end Panel
end Fu

end Directions.BandGap.Lift
