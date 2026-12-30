/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixPairs

/-!
# The three shapes in their original scaling
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {n : ℕ} {a b c d z t : ℂ}

theorem norm_change (hz : ‖z‖=1) (ht : t*conj t=3) :
    t/z*conj (t/z)=3 := by
  rw [map_div₀,div_mul_div_comm,unit_conj hz,div_one,ht]

theorem echo_change (hn : 0<n) (ha : a^n=1) (hz : z^n=1) (he : a*b=z^2) :
    echo (a/z)=(a+b)/z := by
  have hx := root_unit hn (a:=a/z) (by rw [div_pow,ha,hz,div_one])
  have h : conj (a/z)=b/z := by
    apply mul_left_cancel₀ (unit_ne hx)
    rw [unit_conj hx,div_mul_div_comm,he,sq z,div_self (mul_ne_zero
      (unit_ne (root_unit hn hz)) (unit_ne (root_unit hn hz)))]
  rw [echo,h,add_div]

theorem no_flat (hn : Odd n) (hc : Nat.Coprime 3 n) (ha : a^n=1)
    (hb : b^n=1) (hz : z^n=1) (he : (z+z-(a+b))*conj (z+z-(a+b))=3) : False := by
  have hu := root_unit (positive hn) hz
  have h := norm_change hu he
  rw [sub_div,add_div,add_div,div_self (unit_ne hu)] at h
  apply no_double_pair hn hc (a:=a/z) (b:=b/z)
    (by rw [div_pow,ha,hz,div_one]) (by rw [div_pow,hb,hz,div_one])
  rw [show 2-a/z-b/z=1+1-(a/z+b/z) by ring]
  exact h

theorem no_middle (hn : Odd n) (hc : Nat.Coprime 3 n) (ha : a^n=1)
    (hz : z^n=1) (hd : d^n=1) (hp : a*b=z^2)
    (he : (a+b-(z+d))*conj (a+b-(z+d))=3) : False := by
  have hu := root_unit (positive hn) hz
  have h := norm_change hu he
  rw [sub_div,add_div z d,div_self (unit_ne hu)] at h
  apply no_one_pair hn hc (a:=a/z) (z:=d/z)
    (by rw [div_pow,ha,hz,div_one]) (by rw [div_pow,hd,hz,div_one])
  rw [echo_change (positive hn) ha hz hp,sub_sub]
  exact h

theorem no_quad (hn : Odd n) (hc : Nat.Coprime 3 n) (ha : a^n=1)
    (hb : b^n=1) (h₁ : c^n=1) (hz : z^n=1) (hp : a*b=c*d)
    (he : (a+b+(c+d)-z)*conj (a+b+(c+d)-z)=3) : False := by
  obtain ⟨k,hk⟩ := hn
  have hu : Odd n := ⟨k,hk⟩
  let y := (a*b)^(k+1)
  have hy : y^n=1 := by
    unfold y
    rw [←pow_mul,mul_comm (k+1),pow_mul,mul_pow,ha,hb,mul_one,one_pow]
  have hq : a*b=y^2 := by
    unfold y
    rw [←pow_mul,show (k+1)*2=n+1 by omega,pow_succ,mul_pow,ha,hb,mul_one,one_mul]
  have h := norm_change (root_unit (positive hu) hy) he
  rw [sub_div,add_div] at h
  apply no_two_pairs hu hc (a:=a/y) (b:=c/y) (z:=z/y)
    (by rw [div_pow,ha,hy,div_one]) (by rw [div_pow,h₁,hy,div_one])
    (by rw [div_pow,hz,hy,div_one])
  rw [echo_change (positive hu) ha hy hq,echo_change (positive hu) h₁ hy (hp.symm.trans hq)]
  exact h

end Six
end Fu

end Directions.BandGap.Lift
