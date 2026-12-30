module

public import Addenda.Results.RadiusCases

/-!
# Rational coefficients in the ten-term relation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

theorem rational_sum (hh : 0 < h) (hx : x^h = 1) (hy : y^h = 1) (hz : z^h = 1)
    (hj : (j:ℂ) ≠ 0) (hu : ‖(j:ℂ)‖ ≠ 1) (hd : x ≠ y) :
    x+y ≠ j*z := by
  intro he
  have ht : IsIntegral ℤ (j:ℂ) := by
    have ht := ((Chord.integral_root hh hx).add (Chord.integral_root hh hy)).mul
      (Chord.integral_root hh (conjugate hz))
    rwa [he,mul_assoc,unit_conj (pow_unit hh hz),mul_one] at ht
  obtain ⟨m,hm⟩ := ht.mem_range_ratCast_iff.mp ⟨j,rfl⟩
  have hl := Duo.unit_pair (pow_unit hh hx) (pow_unit hh hy) hd
  rw [he,norm_mul,pow_unit hh hz,mul_one,←hm,Complex.norm_intCast] at hl
  have h₁ : |m| < 2 := by exact_mod_cast hl
  have h₂ : m ≠ 0 := fun h => hj (by rw [←hm,h,Int.cast_zero])
  exact hu (by rw [←hm,Complex.norm_intCast,←Int.cast_abs,show |m| = 1 by have := abs_pos.mpr h₂;omega,Int.cast_one])

theorem Aligned.exclude (H : Aligned j x z w) (hh : 0 < h)
    (hj : (j:ℂ) ≠ 0) (hu : ‖(j:ℂ)‖ ≠ 1)
    (hx : x^h = 1) (hz : z^h = 1) (hw : w^h = 1)
    (hx' : x ≠ 1) (hd : x ≠ z) (hw' : w ≠ conj w) (hs : x+1+z ≠ 0) :
    Exclude j x z w := by
  have az := pow_unit hh hz
  have aw := pow_unit hh hw
  have hreal (he : conj x+1+conj z = x+1+z) : False := by
    unfold Aligned at H
    rw [he] at H
    exact hw' (add_right_cancel (mul_left_cancel₀ hs H))
  have hv : x+z ≠ 0 := by
    intro he
    apply hreal
    rw [add_right_comm,add_right_comm x,←map_add,he,map_zero]
  refine ⟨mul_ne_zero hj (unit_ne az),?_,by rw [←mul_add];exact mul_ne_zero hj hv,?_,?_,?_,
    by rw [←mul_add];exact mul_ne_zero (unit_ne aw) hv,?_,
    hw',unit_ne aw,mul_ne_zero (unit_ne aw) (unit_ne (pow_unit hh hx)),
    mul_ne_zero (unit_ne aw) (unit_ne az)⟩
  · rw [map_mul,map_ratCast]
    intro he
    have h := mul_left_cancel₀ hj he
    exact hreal (by rw [h,starRingEnd_self_apply];ring)
  · intro he
    rw [←mul_add] at he
    exact rational_sum (j := j⁻¹) hh hx hz (conjugate hw)
      (by rw [Rat.cast_inv];exact inv_ne_zero hj)
      (by rw [Rat.cast_inv,norm_inv];intro h;exact hu (by simpa using congrArg Inv.inv h)) hd
      (by rw [Rat.cast_inv,←he,inv_mul_cancel_left₀ hj])
  · have hl : conj w ≠ conj (w*x) := by
      intro he
      exact hx' ((mul_left_cancel₀ (unit_ne aw)) ((starRingEnd ℂ).injective he.symm |>.trans
        (mul_one w).symm))
    exact Ne.symm (rational_sum hh (conjugate hw) (conjugate
      (show (w*x)^h = 1 by rw [mul_pow,hw,hx,one_mul])) hz hj hu hl)
  · rw [←add_mul]
    refine mul_ne_zero ?_ (unit_ne az)
    intro he
    exact hu (by rw [eq_neg_of_add_eq_zero_left he,norm_neg,aw])
  intro he
  have ht := congrArg norm he
  rw [norm_mul,az,mul_one,norm_conj,norm_mul,aw,az,one_mul] at ht
  exact hu ht



/-- The odd part of the order need not be prime. -/
structure High (z : ℂ) (l : ℕ) : Prop where
  odd : Odd l
  divides : ∀ e : ℕ, z^e = 1 → l ∣ e
  avoids : ∀ e : ℕ, 0 < e → e ≤ 6 → ¬ l ∣ 210*e

theorem High.of_large (ho : Odd l) (hl : 525 < l)
    (hd : ∀ e : ℕ, z^e = 1 → l ∣ e) : High z l := by
  refine ⟨ho,hd,fun e he he' ht => ?_⟩
  have hc := (Nat.coprime_two_right.mpr ho)
  have hu : l ∣ 105*e := hc.dvd_of_dvd_mul_left (by rw [←mul_assoc];exact ht)
  by_cases h : e = 6
  · subst e
    have : l ∣ 315 := hc.dvd_of_dvd_mul_left hu
    exact (not_le.mpr hl) ((Nat.le_of_dvd (by decide : 0 < 315) this).trans (by decide))
  have := Nat.le_of_dvd (by omega : 0 < 105*e) hu
  omega

theorem High.ne (H : High z l) (he : 0 < n) (he' : n ≤ 6) : z^n ≠ 1 :=
  fun h => H.avoids n he he' (dvd_mul_of_dvd_right (H.divides n h) _)

theorem High.long (H : High z l) (hh : 0 < h) (hz : z^h = 1) (k : ℕ)
    {d : ℕ} (hd : d.Coprime h) : Long (z^(210*2^k*d)) := by
  refine ⟨by rw [norm_pow,pow_unit hh hz,one_pow],fun e he he' ht => ?_⟩
  rw [←pow_mul] at ht
  have hv := H.divides _ ht
  rw [show 210*2^k*d*e = (210*e)*(2^k*d) by ring] at hv
  have hc : (2^k*d).Coprime l :=
    ((Nat.coprime_two_left.mpr H.odd).pow_left k).mul_left
      (hd.of_dvd_right (H.divides h hz))
  exact H.avoids e he he' (hc.symm.dvd_of_dvd_mul_right hv)

theorem High.separated (H : High z l) (hh : 0 < h)
    (hj : (j:ℂ) ≠ 0) (hu : ‖(j:ℂ)‖ ≠ 1)
    (hx : x^h = 1) (hz : z^h = 1) (hw : w^h = 1)
    (hx' : x ≠ 1) (hd : x ≠ z) (hw' : w ≠ conj w) (hs : x+1+z ≠ 0) :
    ¬ Aligned j x z w := by
  intro ha
  have E := ha.exclude hh hj hu hx hz hw hx' hd hw' hs
  obtain ⟨k,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hh.ne'
  obtain ⟨u,hc,hp⟩ := Conductor.step (h := 210*2^k) (k := 10) hh (by
    intro r hr hr'
    apply dvd_mul_of_dvd_left
    interval_cases r <;> first | decide | contradiction)
  have F := ha.frequencies hh hp hx hz hw
  have L := H.long hh hz k hc
  have ht := F.tied hj hu (pow_unit hh hx) (pow_unit hh hz) (pow_unit hh hw) L.real
  let e := 210*2^k*u
  obtain ⟨d,hd,hd',he⟩ : ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ x^e = (z^e)^d := by
    rcases ht with he|he|he
    · have h₁ : (x^e)^m = 1 := by
        rw [←pow_mul,show e*m = (2^k*m)*(210*u) by unfold e;ring,pow_mul,hx,one_pow]
      exact ⟨0,by decide,by decide,by rw [zpow_zero];exact real_root ho h₁ he⟩
    · exact ⟨1,by decide,by decide,by rw [zpow_one];exact he⟩
    exact ⟨-1,by decide,by decide,by rw [←L.flip,zpow_one];exact he⟩
  change Collected j x z w (x^e) (z^e) (w^e) at F
  rw [he] at F
  exact E.none L hd hd' F

end Radius

end Directions
