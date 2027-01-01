/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillPack
public import Profile31.Fill.CGFillEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! Mahler estimates for all large cardinalities at a root of an
arbitrary nonzero integer polynomial. -/

open Real Polynomial

variable {q : ℂ} {k n : ℕ} {P : ℤ[X]} {ε : ℝ}

def polyFactor (P : ℤ[X]) : ℝ := 4+log 11+4*P.natDegree

theorem polyFactor_nonneg (P : ℤ[X]) : 0 ≤ polyFactor P := by
  have := log_nonneg (by norm_num : (1:ℝ) ≤ 11)
  unfold polyFactor
  positivity

theorem logs_of_root (hp : P ≠ 0) (hz : (complexify P).eval q=0)
    (hn : 1 ≤ n) (ht : k < (n+1)^3*(digits ((n+1)^3) q (n+1)).card) :
    1+log (1+k:ℝ) ≤ polyFactor P*(1+log n)+((n:ℝ)+1)*log (complexify P).mahlerMeasure := by
  let M := (complexify P).mahlerMeasure
  let m := n+1
  let T := ((m:ℝ)^4)^P.natDegree*M^m
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by unfold m;omega)
  have hm' : 0 < (m:ℝ) := by linarith
  have hM : 1 ≤ M := one_le_mahlerMeasure_of_ne_zero hp
  have hM' : 0 < M := by linarith
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hm))
    (one_le_pow₀ hM)
  have hh : ((digits (m^3) q m).card:ℝ) ≤ 2+8*T := by
    have hu := count_mahler hp hz m (m^3)
    rw [Nat.cast_pow,←pow_succ',mul_assoc 8] at hu
    exact hu
  have hs : (k:ℝ) ≤ (m:ℝ)^3*(2+8*T) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
    exact_mod_cast ht.le
  have hu : 1+(k:ℝ) ≤ 11*m^3*T := by
    have hu := one_le_pow₀ (n:=3) hm
    have hv := mul_le_mul_of_nonneg_left hT (show 0 ≤ (m:ℝ)^3 by positivity)
    linarith
  have hl := log_le_log (by positivity) hu
  unfold T at hl
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at hl
  unfold m M at hl
  push_cast at hl
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ := log_nonneg hn'
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 11)
  have h₃ := mul_le_mul_of_nonneg_left (one_log hn') (Nat.cast_nonneg P.natDegree (α:=ℝ))
  unfold polyFactor
  linarith [one_log hn',mul_nonneg h₁ h₂]

theorem root_bound (hq : 1 < ‖q‖) (hp : P ≠ 0) (hz : (complexify P).eval q=0)
    (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (cost A q:ℝ)*(1+log (1+k:ℝ)) ≤ (k:ℝ)*(log (complexify P).mahlerMeasure+ε) := by
  have ha := polyFactor_nonneg P
  have hb : 0 ≤ log (complexify P).mahlerMeasure :=
    log_nonneg (one_le_mahlerMeasure_of_ne_zero hp)
  have hs := err_small (7*polyFactor P+13*log (complexify P).mahlerMeasure)
    (show 0 ≤ polyFactor P+2*log (complexify P).mahlerMeasure by positivity) he
  filter_upwards [eventually_ge_atTop 2,hs] with k hk hh
  obtain ⟨A,n,h₀,h₁,ha,_,hL,hc⟩ :=
    algebraic_test hq hk ha hb (fun _ => logs_of_root hp hz)
  exact ⟨A,h₀,h₁,ha,hc.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hh n hL) _) (by positivity))⟩

end Directions.Critical.ComplexGap.Fill

namespace Directions.Critical.ComplexGap

open Polynomial Real

variable {P : ℤ[X]} {q : ℂ} {ε : ℝ}

private theorem as_root (hz : aeval q P=0) : (Fill.complexify P).eval q=0 := by
  rwa [aeval_def,algebraMap_int_eq,←eval_map] at hz

/-- A digit count for any annihilating polynomial, even with repeated roots. -/
theorem digits_upper_mahler (hp : P ≠ 0) (hz : aeval q P=0) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤
      2+8*((n:ℝ)*H)^P.natDegree*(P.map (algebraMap ℤ ℂ)).mahlerMeasure^n := by
  rw [algebraMap_int_eq]
  exact Fill.count_mahler hp (as_root hz) n H

/-- Taking P to be the primitive minimal polynomial gives the logarithmic
Mahler bound at every fixed algebraic multiplier of modulus greater than one. -/
theorem mismatch_upper_mahler (hq : 1<‖q‖) (hp : P ≠ 0)
    (hz : aeval q P=0) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        ((1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card:ℕ):ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) := by
  rw [algebraMap_int_eq]
  exact Fill.root_bound hq hp (as_root hz) he

theorem triangle_upper_mahler (hq : 1<‖q‖) (hp : P ≠ 0) (hz : aeval q P=0) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A (triangle q):ℝ)*(1+log (1+k:ℝ)) ≤
          (k:ℝ)*(log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) := by
  filter_upwards [mismatch_upper_mahler hq hp hz he] with k h
  obtain ⟨A,h₀,h₁,ha,hc⟩ := h
  have hl : 0 ≤ 1+log (1+k:ℝ) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (by positivity)))
  exact ⟨A,h₀,h₁,ha,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triangle_price hq h₀)) hl).trans hc⟩

end Directions.Critical.ComplexGap
