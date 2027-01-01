/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricProfile

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open Real Label.General
open scoped Pointwise Topology
variable {g : Fin d → ℂ}

open GrowthTypes
variable {s D : ℕ} {b : Bool}

def Diverges (T : Finset Point) (d : ℕ) :=
  ∀ mark : ℕ → Bool, Tendsto (fun k : ℕ => Free.value d k (leastExcess T k (mark k)))
    atTop atTop

theorem larger (hl : Law T s b) (hs : d<s) : Diverges T d := by
  obtain ⟨c,hc,hu⟩ := hl.lower
  intro mark
  apply tendsto_atTop.mpr
  intro a
  let R := max a 1
  have hp : 0<R := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [Strip.scale,scale_small s ((3*R)^s/c^d) (by positivity) true] with k hh hsmall
  obtain ⟨hk,hl,hll,_,hw,hf⟩ := hh
  have hℓ := zero_lt_one.trans_le hll
  have hw' := zero_lt_one.trans_le (one_W k)
  have hk' : 0<(k:ℝ) := by positivity
  let m : ℝ := (leastExcess T k (mark k):ℝ)/k
  have hm : 0≤m := by unfold m;positivity
  refine (le_max_left a 1).trans (le_of_not_gt (fun h => ?_))
  change m^d * log k / log (log k)<R at h
  rw [div_lt_iff₀ hℓ] at h
  obtain ⟨A,hA,he⟩ := minimum_attained T hk (mark k)
  have hlow := hu A (hA.1.symm ▸ hk)
  rw [he,hA.1] at hlow
  have h₁ : c≤m^s*W k := by
    unfold m
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (le_mul_of_one_le_right (by positivity) (one_factor b k)).trans hlow
  have h₂ : m^d*W k ≤ 3*R*factor true k := by
    linarith only [mul_le_mul_of_nonneg_left hw (pow_nonneg hm d),h,
      mul_le_mul_of_nonneg_left hf hp.le]
  have h₃ := pow_le_pow_left₀ hc.le h₁ d
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ s
  rw [mul_pow,←pow_mul,Nat.mul_comm s d] at h₃
  rw [mul_pow,←pow_mul,mul_pow (3*R)] at h₄
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hsmall
  have h₅ : W k*W k^d ≤ W k^s := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (one_W k) hs
  linarith only [mul_le_mul_of_nonneg_left h₅ (show 0≤m^(d*s) by positivity),
    mul_le_mul_of_nonneg_left h₃ hw'.le,h₄,hsmall]


end Toric

end ComplexGap

end Directions.Critical
