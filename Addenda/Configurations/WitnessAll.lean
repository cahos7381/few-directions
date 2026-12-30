module

public import Addenda.Configurations.WitnessCount
public import Addenda.Configurations.OrderReal

/-!
# Exactness of the 120-gon for all roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PolygonTest

open Directions.Torsion

variable {z p q : ℂ} {i j a b : ℕ}

open Conductor IntermediateField

variable {x y : ℂ}

theorem in_field (z : ℂ) (a : ℕ) : eye z a ∈ ℚ⟮z⟯ := by
  have ht := mem_adjoin_simple_self ℚ z
  have hs b : sine z b ∈ ℚ⟮z⟯ := add_mem (pow_mem ht b) (pow_mem ht _)
  exact div_mem (hs a) (hs 7)

theorem add_eq (hz : IsPrimitiveRoot z 120) : eye z 28 + eye z 25 * z^53 = z^25 := by
  rw [eye,eye,div_mul_eq_mul_div,←add_div,div_eq_iff (den hz)]
  simp only [sine,add_mul,mul_add,←pow_add]
  rw [reduce_power hz (25+53),reduce_power hz (60-25+53)]
  norm_num [short]
  ring

theorem cube_test (hz : IsPrimitiveRoot z 120) :
    (-(z^53)*(eye z 28 + eye z 25 * z^53))^40 = 1 := by
  rw [add_eq hz,neg_mul,←pow_add,Even.neg_pow (by decide : Even 40),←pow_mul,
    show (53+25)*40 = 120*26 by decide,pow_mul,hz.pow_eq_one,one_pow]

theorem eye28 (hz : IsPrimitiveRoot z 120) : eye z 28 ≠ 0 :=
  eye_ne hz (by decide +kernel)

theorem eye25 (hz : IsPrimitiveRoot z 120) : eye z 25 ≠ 0 :=
  eye_ne hz (by decide +kernel)

theorem triangle_bound (hz : IsPrimitiveRoot z 120) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ht : triangle (eye z 28) (eye z 25) x y) : y^120 = 1 := by
  have hr := eye_conj hz (by decide : 28 ≤ 60)
  have hs := eye_conj hz (by decide : 25 ≤ 60)
  have h := unit_choice hr hs (eye28 hz) (eye25 hz) (show ‖x*y‖ = 1 by rw [norm_mul,hx,hy,one_mul])
    (show ‖z^53‖ = 1 by rw [norm_pow,unit hz,one_pow]) (ht.norm hx hy)
    (by rw [add_eq hz,norm_pow,unit hz,one_pow])
  rw [show 120 = 3 * 40 by decide,pow_mul,ht.cube]
  rcases h with h|h
  · rw [h,cube_test hz]
  have hc := congrArg conj (cube_test hz)
  rw [map_pow,map_mul,map_neg,map_add,map_mul,hr,hs,map_one] at hc
  rwa [h]

theorem full (hz : IsPrimitiveRoot z 120)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (hm : fan (eye z 28) x = fan (eye z 25) y) : x^120 = 1 ∧ y^120 = 1 := by
  rcases reduce_pair (by decide : 0 < 120) (by decide) hz.pow_eq_one
    (in_field z 28) (in_field z 25) (eye_conj hz (by decide)) (eye_conj hz (by decide))
    (eye28 hz) (eye25 hz) (p_off hz) (q_off hz) (apart hz) hx hy hm with h|⟨h₁,h₂,h₃,ht⟩
  · exact h
  have h₄ := triangle_bound hz (norm_eq_one_of_pow_eq_one h₁ (by decide))
    (norm_eq_one_of_pow_eq_one h₂ (by decide)) ht
  rw [mul_pow,h₄,mul_one] at h₃
  exact ⟨h₃,h₄⟩

end PolygonTest

end Directions
