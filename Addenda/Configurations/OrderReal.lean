module

public import Addenda.Configurations.OrderTriangle

/-!
# Reduction to a finite polygon for observations in a real cyclotomic field
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

theorem pow_unit (ht : 0 < h) (hx : x^h = 1) : ‖x‖ = 1 :=
  norm_eq_one_of_pow_eq_one hx ht.ne'

theorem conjugate (hx : x^h = 1) : (conj x)^h = 1 := by rw [←map_pow,hx,map_one]

theorem classify (hh : 2 ∣ h)
    (hr : conj p = p) (hs : conj q = q) (hp₀ : p ≠ 0) (hq₀ : q ≠ 0)
    (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1) (hap : p^2 ≠ q^2)
    (hn : 0 < n) (hx : x^n = 1) (hy : y^n = 1)
    (heq : realEq p q x y) {c : ℕ} (hc : c.Coprime n)
    (hb : Balanced (x^(h*c)) (y^(h*c)) (x^(h*c)*conj (y^(h*c))) (-q*x) (p*y) (x*conj y)) :
    (x^h = 1 ∧ y^h = 1) ∨
    (x^(3*h) = 1 ∧ y^(3*h) = 1 ∧ (x*y)^h = 1 ∧ triangle p q x y) := by
  have ax := norm_eq_one_of_pow_eq_one hx hn.ne'
  have ay := norm_eq_one_of_pow_eq_one hy hn.ne'
  have au : ‖x^(h*c)‖ = 1 := by rw [norm_pow,ax,one_pow]
  have av : ‖y^(h*c)‖ = 1 := by rw [norm_pow,ay,one_pow]
  by_cases hu : conj (x^(h*c)) = x^(h*c)
  · left
    have hv : conj (y^(h*c)) = y^(h*c) := by
      by_contra hne
      have hl := hb.flip.link hne (mul_ne_zero hp₀ (unit_ne ay))
        (by simpa only [norm_mul,ax,norm_conj,ay,mul_one] using ho)
      rw [hu] at hl
      have hl' := hl.elim id id
      exact hne (by rw [←hl',hu])
    have hev : 2 ∣ h*c := dvd_mul_of_dvd_left hh c
    have hf := sign_case ax ay hp₀ hq₀ hr hs ho ho' hap heq hev hb
      (sign_of_real au hu) (sign_of_real av hv)
    exact ⟨lower hx hc hf.1,lower hy hc hf.2⟩
  right
  have hd' := real_norm hr hs hap
  obtain ⟨hx',hy',ht⟩ := nonreal ax ay au hq₀ ho' hd' hr hb hu
  have hv := (links ax ay au hq₀ ho' hd' hb hu).1
  refine ⟨lower hx hc ?_,lower hy hc ?_,lower (n := n) ?_ hc ?_,ht⟩
  · rw [mul_assoc,mul_comm 3,pow_mul,hx']
  · rw [mul_assoc,mul_comm 3,pow_mul,hy']
  · rw [mul_pow,hx,hy,one_mul]
  rw [mul_pow,hv,unit_conj au]

theorem dichotomy (hh : 30 ∣ h) (hz : z^h = 1) (hp : p ∈ ℚ⟮z⟯) (hq : q ∈ ℚ⟮z⟯)
    (hr : conj p = p) (hs : conj q = q) (hp₀ : p ≠ 0) (hq₀ : q ≠ 0)
    (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1) (hap : p^2 ≠ q^2)
    (hn : 0 < n) (hd : h ∣ n) (hx : x^n = 1) (hy : y^n = 1)
    (hm : fan p x = fan q y) :
    (x^h = 1 ∧ y^h = 1) ∨
    (x^(3*h) = 1 ∧ y^(3*h) = 1 ∧ (x*y)^h = 1 ∧ triangle p q x y) := by
  have ax := norm_eq_one_of_pow_eq_one hx hn.ne'
  have ay := norm_eq_one_of_pow_eq_one hy hn.ne'
  have heq := realEq_of_fan ax ay hr hs ho ho' hm
  obtain ⟨c,hc,hb⟩ := step_balance hh hz hp hq hr hs heq hn hd hx hy
  exact classify (dvd_trans (by decide : 2 ∣ 30) hh) hr hs hp₀ hq₀ ho ho' hap hn hx hy heq hc hb

theorem reduce_pair (hpos : 0 < h) (hh : 30 ∣ h) (hz : z^h = 1)
    (hp : p ∈ ℚ⟮z⟯) (hq : q ∈ ℚ⟮z⟯) (hr : conj p = p) (hs : conj q = q)
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1)
    (hap : p^2 ≠ q^2)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (hm : fan p x = fan q y) :
    (x^h = 1 ∧ y^h = 1) ∨
    (x^(3*h) = 1 ∧ y^(3*h) = 1 ∧ (x*y)^h = 1 ∧ triangle p q x y) := by
  obtain ⟨r,hr',hx⟩ := hx
  obtain ⟨s,hs',hy⟩ := hy
  apply dichotomy hh hz hp hq hr hs hp₀ hq₀ ho ho' hap
    (Nat.mul_pos hpos (Nat.mul_pos hr' hs')) (dvd_mul_right _ _) _ _ hm
  · rw [pow_mul',pow_mul,hx,one_pow,one_pow]
  rw [pow_mul',mul_comm r s,pow_mul,hy,one_pow,one_pow]


theorem triangle.norm (ht : triangle p q x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖p+q*(x*y)‖ = 1 := by
  have he := congrArg (fun a : ℂ => ‖a‖) ht
  simpa only [norm_mul,hx,mul_one,norm_neg,norm_pow,hy,one_pow] using he

theorem triangle.cube (ht : triangle p q x y) :
    y^3 = -(x*y)*(p+q*(x*y)) := by
  unfold triangle at ht
  linear_combination y * ht

theorem unit_choice (hr : conj p = p) (hs : conj q = q) (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h₁ : ‖p+q*u‖ = 1) (h₂ : ‖p+q*v‖ = 1) :
    u = v ∨ u = conj v := by
  have h := unit_conj h₁
  have h' := unit_conj h₂
  rw [map_add,map_mul,hr,hs] at h h'
  have he : u+conj u = v+conj v := by
    apply mul_left_cancel₀ (mul_ne_zero hp hq)
    linear_combination h-h' - q^2*unit_conj hu + q^2*unit_conj hv
  rw [←sub_eq_zero,←sub_eq_zero (a := u) (b := conj v),←mul_eq_zero]
  linear_combination u*he - unit_conj hu + unit_conj hv

end Conductor

end Directions
