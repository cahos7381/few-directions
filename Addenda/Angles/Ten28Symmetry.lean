module

public import Addenda.Angles.Ten28Triple

/-!
# Three distinct trace levels cannot have a reflection axis of odd order
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}


structure Index (h : ℕ) (σ : ℂ ≃+* ℂ) (a : ℂ) : Prop where
  move : σ a = next a
  back : (σ^h.totient) a = a
  real : conj a = a

theorem triple (ho : Odd h) (ha : Index h σ a) (hb : Index h σ b) (hc : Index h σ c)
    (ht : Index h σ t) (hu : Index h σ u) (hv : Index h σ v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haz : 2-a ≠ 0) (hbz : 2-b ≠ 0) (hcz : 2-c ≠ 0) (hr : r ≠ 0)
    (he : t-u = r*(a-b)*(2-c)) (hf : t-v = r*(a-c)*(2-b))
    (hg : u-v = r*(b-c)*(2-a)) : False := by
  have hs := forced_sum ha.move hb.move hc.move ht.move hu.move hr hab hcz he
  have hs' := forced_sum ha.move hc.move hb.move ht.move hv.move hr hac hbz hf
  have hs'' := forced_sum hb.move hc.move ha.move hu.move hv.move hr hbc haz hg
  have hj : σ r/r = r := by
    apply mul_right_cancel₀ haz
    apply mul_right_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination hs' - hs + hg
  have hq : σ r = r^2 := by rw [sq,←div_eq_iff hr]; exact hj
  have hr' : (σ^h.totient) r = r := by
    have hl := congrArg (σ^h.totient) he
    simp only [map_sub,map_mul,map_ofNat,ht.back,hu.back,ha.back,hb.back,hc.back] at hl
    exact mul_right_cancel₀ (sub_ne_zero.mpr hab)
      (mul_right_cancel₀ hcz (hl.symm.trans he))
  have hr'' : conj r = r := by
    have hl := congrArg (conj : ℂ → ℂ) he
    simp only [map_sub,map_mul,map_ofNat,ht.real,hu.real,ha.real,hb.real,hc.real] at hl
    exact mul_right_cancel₀ (sub_ne_zero.mpr hab)
      (mul_right_cancel₀ hcz (hl.symm.trans he))
  have hr₁ := periodic_real (Nat.totient_pos.mpr ho.pos) hq hr' hr hr''
  rw [hj,hr₁] at hs hs' hs''
  have hval : t = 2*a+b*c := by linear_combination (hs + hs' - hs'')/2
  have ht' := ht.move
  rw [hval,map_add,map_mul,map_mul,map_ofNat,ha.move,hb.move,hc.move] at ht'
  unfold next at ht'
  apply next_impossible ha.move hb.move hc.move hab hac hbc
  linear_combination -ht'/2

end Directions.Ten28
