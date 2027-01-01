/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGUpper
public import Lehmer31.Complex.CGExternal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Exponential size of the tests from the planar packing bound. -/

theorem mass_one (q : ℂ) : 1 ≤ mass q := by
  apply Multiset.one_le_prod
  intro a ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  exact le_max_left _ _

def degreeFactor (q : ℂ) := 1 + 4*(((minpoly ℤ q).natDegree):ℝ)

theorem tower_upper {q : ℂ} (hi : IsIntegral ℤ q) {n k : ℕ}
    (hn : 2≤n) (hk : k ≤ n*(digits (n^3) q n).card) :
    1+Real.log (1+k:ℝ) ≤ 1+Real.log 11+degreeFactor q * Real.log n + n*Real.log (mass q) := by
  let d := (minpoly ℤ q).natDegree
  have h₀ : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have h₁ : 0<(n:ℝ) := by linarith
  have hm := mass_positive hi
  have hd := digits_upper_all hi (n^3) n
  rw [Nat.cast_pow,←pow_succ',mul_assoc 8] at hd
  let Z := ((n:ℝ)^4)^d * mass q ^ n
  have hz : 1≤Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ h₀))
    (one_le_pow₀ (mass_one q))
  have hv : (k:ℝ) ≤ (n:ℝ)*(2+8*Z) := by
    have he : (k:ℝ) ≤ (n:ℝ)*((digits (n^3) q n).card:ℝ) := by exact_mod_cast hk
    exact he.trans (mul_le_mul_of_nonneg_left hd h₁.le)
  have ht : 1+(k:ℝ) ≤ 11*n*Z := by nlinarith
  apply (add_le_add_right (Real.log_le_log (by positivity) ht) 1).trans
  unfold Z degreeFactor
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) h₁.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  unfold d
  push_cast
  exact le_of_eq (by ring)

def ceilingRate (q : ℂ) (n : ℕ) : ℝ :=
  (1+2/(n:ℝ)) * ((1+Real.log 11)/n + degreeFactor q * (Real.log n/n) + Real.log (mass q))

theorem ceilingRate_tendsto (q : ℂ) :
    Tendsto (ceilingRate q) atTop (nhds (Real.log (mass q))) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => Real.log (n:ℝ)/n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hu : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht
  have hv : Tendsto (fun n : ℕ => (1+Real.log 11)/n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht
  unfold ceilingRate
  simpa only [add_zero,mul_zero,zero_add,one_mul] using
    (hu.const_add 1).mul ((hv.add (hr.const_mul (degreeFactor q))).add_const (Real.log (mass q)))

theorem lower_rate {q : ℂ} {C : ℝ} {n k e : ℕ} (hn : 2≤n) (hl : n^3 ≤ k)
    (hu : 1+Real.log (1+k:ℝ) ≤ 1+Real.log 11+degreeFactor q * Real.log n + n*Real.log (mass q))
    (hd : n^2 * e ≤ (n+2)*k)
    (hC : 0<C) (hb : (k:ℝ) ≤ C*e*(1+Real.log (1+k:ℝ))) : 1 ≤ C * ceilingRate q n := by
  have hn' : 0<(n:ℝ) := by positivity
  have hk' : 0<(k:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity : 0<n^3) hl
  have he : (n:ℝ)^2 * e ≤ ((n:ℝ)+2)*k := by exact_mod_cast hd
  have hp : 0≤1+Real.log (1+k:ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have ht : (n:ℝ)^2*k ≤ C*((n:ℝ)+2)*k*(1+Real.log (1+k:ℝ)) := by
    calc
      _ ≤ (n:ℝ)^2 * (C*e*(1+Real.log (1+k:ℝ))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C*((n:ℝ)^2*e)*(1+Real.log (1+k:ℝ)) := by ring
      _ ≤ C*(((n:ℝ)+2)*k)*(1+Real.log (1+k:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) hp
      _ = _ := by ring
  have hv : (n:ℝ)^2 ≤ C*((n:ℝ)+2)*(1+Real.log (1+k:ℝ)) := by
    apply le_of_mul_le_mul_right _ hk'
    convert ht using 1
    ring
  have hw := hv.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  unfold ceilingRate
  field_simp
  nlinarith only [hw]

end ComplexGap

end Directions.Critical
