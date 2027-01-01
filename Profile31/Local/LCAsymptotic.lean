/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCTrade
public import Profile31.Fill.CGFillMahler

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Leading lower bound, uniform in the affine offsets and in the finite set. -/

open Real Polynomial

variable {q : ℂ} {a : ℝ}

theorem measure_identity (q : ℂ) :
    ((primitivePoly q).map (algebraMap ℤ ℂ)).mahlerMeasure = weightedMass q := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
    weightedMass,denom,aroots_def]
  simp

theorem affine_lower (hq : q≠0) (hi : IsAlgebraic ℚ q)
    (ha : a < log (weightedMass q)) (L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {A : Finset ℂ} {e : ℕ} {t : ℂ}, A.card=k →
      Action A e q → t≠0 → Step A (L*e) t → a < (e:ℝ)*log k/k := by
  let ε := (log (weightedMass q)-a)/2
  have hε : 0<ε := by unfold ε;linarith
  obtain ⟨C,hC,h⟩ := affine_trade hq hi hε
  let M := C*((L:ℝ)+1)
  have hM : 0<M := by unfold M;positivity
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hl.eventually (eventually_gt_atTop (a*M/ε))]
    with k hk hu A e t hA hd ht hs
  have hp : 0<(k:ℝ) := by positivity
  have hn : 0<log k := log_pos (by exact_mod_cast (show 1<k by omega))
  have hv := h (card_pos.mp (by omega)) hd ht hs
  rw [hA,Nat.cast_mul] at hv
  have hx : (k:ℝ)*(a+ε) ≤ (e:ℝ)*(log k+M) := by
    unfold ε M at *
    linarith only [hv]
  have hy : a*M < log k*ε := (div_lt_iff₀ hε).mp hu
  rw [lt_div_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ (show 0≤log k+M by positivity)
  linarith only [mul_lt_mul_of_pos_right hy hp,mul_le_mul_of_nonneg_right hx hn.le]

end LocalSize

end ComplexGap

end Directions.Critical
