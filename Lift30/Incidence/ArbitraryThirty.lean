/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryAxes

/-!
# Cyclotomic identities and two poles for regular thirty-gons
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Chord

namespace Wheel.Thirty
open scoped ComplexConjugate

variable {z : ℂ} {k : ℕ}

theorem half (hz : IsPrimitiveRoot z 30) : z^15 = -1 := by
  apply (sq_eq_one_iff.mp (show (z^15)^2 = 1 by rw [←pow_mul];exact hz.pow_eq_one)).resolve_left
  exact hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)

theorem phi (hz : IsPrimitiveRoot z 30) :
    z^8 + z^7 - z^5 - z^4 - z^3 + z + 1 = 0 := by
  have hw (n : ℕ) (hn : 0 < 2*n) (ht : 2*n < 30) : z^n + 1 ≠ 0 := by
    intro he
    have h := eq_neg_of_add_eq_zero_left he
    apply hz.pow_ne_one_of_pos_of_lt hn.ne' ht
    rw [mul_comm,pow_mul,h]
    norm_num
  have hs : z^10 - z^5 + 1 = 0 := by
    apply mul_left_cancel₀ (hw 5 (by decide) (by decide))
    linear_combination half hz
  have hc : z^2 - z + 1 ≠ 0 := by
    intro he
    apply hw 3 (by decide) (by decide)
    linear_combination (z+1)*he
  apply mul_left_cancel₀ hc
  linear_combination hs

theorem star_power (hz : IsPrimitiveRoot z 30) {a b : ℕ} (ha : a + b = 15) :
    conj (z^a) = -z^b := by
  have he := hz.norm'_eq_one (by decide)
  apply mul_left_cancel₀ (pow_ne_zero a (unit_ne he))
  rw [unit_conj (by rw [norm_pow,he,one_pow]),mul_neg,←pow_add,ha,half hz,neg_neg]

theorem conjugate (hz : IsPrimitiveRoot z 30) {a b : ℕ} (he : a+b = 15) :
    conj (z^6 - z^a) = z^b - z^9 := by
  rw [map_sub,star_power hz (show 6 + 9 = 15 by decide),star_power hz he]
  ring

theorem roots_mem (hz : IsPrimitiveRoot z 30) (hk : 0 < k) (i : ℕ) :
    z^i ∈ roots (30*k) := by
  rw [mem_roots (by omega),←pow_mul,mul_comm,pow_mul,pow_mul,hz.pow_eq_one,one_pow,one_pow]

theorem valid (hz : IsPrimitiveRoot z 30) (hk : 0 < k)
    {a b c : ℕ} (hb : a+b = 15) (hc : c+b = 6) (ha : 6 < a) (hl : a ≤ 10) :
    Valid (30*k) (z^6-z^a) := by
  have hn : z^6-z^a ≠ 0 := sub_ne_zero.mpr
    (fun h => ha.ne (hz.pow_inj (by decide) (by omega) h))
  have he : code (z^6-z^a) = z^c := by
    rw [code,div_eq_iff (by simpa only [map_ne_zero] using hn : conj (z^6-z^a) ≠ 0),
      conjugate hz hb,mul_sub,←pow_add,←pow_add,hc,show c+9=a by omega]
  have ho : ‖z^6-z^a‖ ≠ 1 := by
    intro hh
    have hu := unit_conj hh
    rw [map_sub,star_power hz (show 6+9=15 by decide),star_power hz hb] at hu
    have hr : (z^6 - z^a)*(z^b-z^9) = 1 := by
      linear_combination hu
    have hk' : z^6 - z^a = z^6*(1-z^(a-6)) := by
      rw [mul_sub,mul_one,←pow_add,show 6 + (a-6) = a by omega]
    rw [hk',mul_comm (z^6) (1 - _),mul_assoc,mul_sub,←pow_add,←pow_add,
      show 6+9=15 by decide,half hz] at hr
    have hl : z^(6+b) * z^(a-6) = -1 := by
      rw [←pow_add,show 6+b+(a-6)=15 by omega,half hz]
    have hq : (z^(a-6))^2 - z^(a-6) + 1 = 0 := by
      linear_combination -z^(a-6)*hr - (z^(a-6)-1)*hl
    apply hz.pow_ne_one_of_pos_of_lt (l := 6*(a-6)) (by omega) (by omega)
    rw [mul_comm,pow_mul]
    linear_combination ((z^(a-6))^3-1)*(z^(a-6)+1)*hq
  exact ⟨by omega,even_iff_two_dvd.mpr (by omega),hn,ho,he.symm ▸ roots_mem hz hk c⟩

end Wheel.Thirty

end Directions.BandGap.Lift

