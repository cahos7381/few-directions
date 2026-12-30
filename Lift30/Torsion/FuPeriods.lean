/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuRadius

/-!
# Periods forced by the three exceptional cosine equations
-/

@[expose] public section
noncomputable section

namespace Directions.BandGap.Lift.Fu

variable {z a : ℂ} {m : ℕ}

private theorem prime_period {p : ℕ} (hp : Nat.Prime p) (h : z^p=1) (hne : z≠1)
    (hz : z^m=1) : p ∣ m := by
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h) with ht | ht
  · have he := pow_orderOf_eq_one z
    rw [ht,pow_one] at he
    exact (hne he).elim
  rw [←ht]
  exact orderOf_dvd_of_pow_eq_one hz

private theorem root_ne_zero (hm : 0<m) (hz : z^m=1) : z≠0 := by
  rintro rfl
  rw [zero_pow hm.ne'] at hz
  exact zero_ne_one hz

theorem three_dvd (hm : 0 < m) (hz : z^m = 1) (ha : a = (z+z⁻¹)/2)
    (hc : 2*a+1=0) : 3 ∣ m := by
  have hn := root_ne_zero hm hz
  have h : z^2+z+1=0 := calc
    _ = z * (2*a+1) := by rw [ha];field_simp;ring
    _ = 0 := by rw [hc,mul_zero]
  have he : z^3=1 := calc
    _ = 1+(z-1)*(z^2+z+1) := by ring
    _ = 1 := by rw [h,mul_zero,add_zero]
  exact prime_period (by decide) he (by rintro rfl;norm_num at h) hz

theorem five_dvd (hm : 0 < m) (hz : z^m = 1) (ha : a = (z+z⁻¹)/2)
    (hc : 4*a^2+2*a-1=0) : 5 ∣ m := by
  have hn := root_ne_zero hm hz
  have h : z^4+z^3+z^2+z+1=0 := calc
    _ = z^2 * (4*a^2+2*a-1) := by rw [ha];field_simp;ring
    _ = 0 := by rw [hc,mul_zero]
  have he : z^5=1 := calc
    _ = 1+(z-1)*(z^4+z^3+z^2+z+1) := by ring
    _ = 1 := by rw [h,mul_zero,add_zero]
  exact prime_period (by decide) he (by rintro rfl;norm_num at h) hz

theorem fifteen_dvd (hm : 0 < m) (hz : z^m = 1) (ha : a = (z+z⁻¹)/2)
    (hc : 16*a^4 - 8*a^3 - 16*a^2 + 8*a + 1 = 0) :
    IsPrimitiveRoot z 15 ∧ 15 ∣ m := by
  have hn := root_ne_zero hm hz
  have h : z^8-z^7+z^5-z^4+z^3-z+1=0 := calc
    _ = z^4 * (16*a^4-8*a^3-16*a^2+8*a+1) := by rw [ha];field_simp;ring
    _ = 0 := by rw [hc,mul_zero]
  have h₅ : (z^5)^2+z^5+1=0 := calc
    _ = (z^2+z+1)*(z^8-z^7+z^5-z^4+z^3-z+1) := by ring
    _ = 0 := by rw [h,mul_zero]
  have h₃ : (z^3)^4+(z^3)^3+(z^3)^2+z^3+1=0 := calc
    _ = (z^4+z^3+z^2+z+1)*(z^8-z^7+z^5-z^4+z^3-z+1) := by ring
    _ = 0 := by rw [h,mul_zero]
  have he : z^15=1 := calc
    _ = 1+(z^5-1)*((z^5)^2+z^5+1) := by ring
    _ = 1 := by rw [h₅,mul_zero,add_zero]
  have hd := orderOf_dvd_of_pow_eq_one he
  have hne : z^3 ≠ 1 := by intro hh;rw [hh] at h₃;norm_num at h₃
  have hne' : z^5 ≠ 1 := by intro hh;rw [hh] at h₅;norm_num at h₅
  have ht : orderOf z = 15 := by
    have hb := Nat.le_of_dvd (by decide) hd
    have hw := pow_orderOf_eq_one z
    generalize orderOf z = k at *
    interval_cases k <;> try first | exact rfl | (exfalso;revert hd;decide)
    · rw [pow_one] at hw
      simp [hw] at hne
    · exact (hne hw).elim
    exact (hne' hw).elim
  have hp := IsPrimitiveRoot.iff_orderOf.mpr ht
  exact ⟨hp,hp.dvd_of_pow_eq_one _ hz⟩

end Directions.BandGap.Lift.Fu
