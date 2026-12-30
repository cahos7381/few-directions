/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixDigits

/-!
# Fourier inversion on a prime cyclic quotient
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

variable {p i j : ℕ} {ζ : ℂ}

def wave (p : ℕ) (ζ : ℂ) (u : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i∈range p, (ζ^i)^k*u i

theorem geom (hx : ζ^p=1) (hn : ζ≠1) : ∑ k∈range p,ζ^k=0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [geom_sum_mul,hx,sub_self,zero_mul]

theorem orthogonal (hp : 0<p) (hz : IsPrimitiveRoot ζ p) (hi : i<p) (hj : j<p) :
    ∑ k∈range p, ((ζ^i)⁻¹*ζ^j)^k = if i=j then (p:ℂ) else 0 := by
  have hn := pow_ne_zero i (hz.ne_zero hp.ne')
  split
  · rename_i he
    rw [←he,inv_mul_cancel₀ hn]
    simp
  rename_i he
  apply geom
  · rw [mul_pow,inv_pow,←pow_mul,←pow_mul,mul_comm i p,mul_comm j p,pow_mul,pow_mul,
      hz.pow_eq_one,one_pow,one_pow,inv_one,mul_one]
  exact fun h => he (hz.pow_inj hi hj ((inv_mul_eq_one₀ hn).mp h))

theorem recover (hp : 0<p) (hz : IsPrimitiveRoot ζ p) (u : ℕ → ℂ) (hi : i<p) :
    ∑ k∈range p, ((ζ^i)⁻¹)^k*wave p ζ u k = (p:ℂ)*u i := by
  simp only [wave,mul_sum,←mul_assoc,←mul_pow]
  rw [sum_comm]
  calc
    _ = ∑ j∈range p, (if i=j then (p:ℂ) else 0)*u j := by
      apply sum_congr rfl
      intro j hj
      rw [←sum_mul,orthogonal hp hz hi (mem_range.mp hj)]
    _ = _ := by simp [ite_mul,hi]

theorem wave_unique (hp : 0<p) (hz : IsPrimitiveRoot ζ p) {u f : ℕ → ℂ}
    (he : ∀ k<p, wave p ζ u k=wave p ζ f k) (hi : i<p) : u i=f i := by
  apply mul_left_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast hp.ne')
  rw [←recover hp hz _ hi,←recover hp hz f hi]
  exact sum_congr rfl fun k hk => congrArg _ (he _ (mem_range.mp hk))

theorem wave_constant (hp : 0<p) (hz : IsPrimitiveRoot ζ p) {u : ℕ → ℂ} {s : ℂ}
    (he : ∀ k<p, wave p ζ u k=s) :
    s=u 0 := by
  have h := recover hp hz u hp
  simp only [pow_zero,inv_one,one_pow,one_mul] at h
  rw [sum_congr rfl (show ∀ k∈range p,wave p ζ u k=s from
    fun k hk => he _ (mem_range.mp hk)),sum_const,card_range,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast hp.ne') h

theorem parseval (hp : 0<p) (hz : IsPrimitiveRoot ζ p) (u : ℕ → ℂ) :
    ∑ k∈range p, wave p ζ u k*conj (wave p ζ u k) =
      (p:ℂ)*∑ i∈range p, u i*conj (u i) := by
  have h (k : ℕ) : conj (wave p ζ u k)=∑ i∈range p, ((ζ^i)⁻¹)^k*conj (u i) := by
    have hu (i : ℕ) : ‖ζ^i‖=1 := by
      rw [norm_pow,root_unit hp hz.pow_eq_one,one_pow]
    rw [wave,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_mul,map_pow,←Complex.inv_eq_conj (hu i)]
  simp only [h,mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [←sum_mul,←recover hp hz u (mem_range.mp hi)]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

end Six
end Fu

end Directions.BandGap.Lift
