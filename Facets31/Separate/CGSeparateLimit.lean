/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateBalance

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! Both limits are uniform in the multiplier and in the choice of
a marked or unmarked baseline. -/

open Real LocalSize

variable {q : ℕ → ℂ} {l : ℝ}

def tol (l : ℝ) := (3+2*log l)/l

theorem tol_lower (hl : 64≤l) : 1/l≤tol l := by
  have hp : 0<l := by linarith
  have hv := log_nonneg (show 1≤l by linarith)
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem tol_zero : Tendsto (fun k : ℕ => tol (log (log k))) atTop (nhds 0) := by
  have hs : Tendsto (fun x : ℝ => log x/x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht : Tendsto (fun x : ℝ => 3/x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto tol atTop (nhds 0) := by
    unfold tol
    simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using ht.add (hs.const_mul 2)
  exact hu.comp Fibres.loglog_top

theorem limit_of {a : ℝ} {f : ℕ → ℝ}
    (hs : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (h : ∀ k, Transcendental ℚ (q k) → 2≤k → 64≤log (log k) →
      a-tol (log (log k))≤f k ∧ f k≤a+tol (log (log k))) :
    Tendsto f atTop (nhds a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop 2,hs,
    Fibres.loglog_top.eventually (eventually_ge_atTop 64),
    tol_zero.eventually (gt_mem_nhds he)] with k hk ht hl hm
  obtain ⟨hu,hv⟩ := h k ht hk hl
  rw [Real.dist_eq,abs_lt]
  change tol (log (log k))<ε at hm
  constructor <;> linarith only [hu,hv,hm]

theorem sum_limit (hs : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => scaled (mismatch (q k)) k (mark k)-log (log k))
      atTop (nhds 1) := by
  apply limit_of hs
  intro k ht hk hl
  obtain ⟨hu,hv⟩ := mismatch_interval ht hk hl (mark k)
  have hh := (unit_small (positive hk) hl).trans (tol_lower hl)
  have hx := unit_nonneg (positive hk)
  constructor <;> linarith only [hu,hv,hh,hx]

theorem worst_limit (hs : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => scaled (worst (q k)) k (mark k)-log (log k)+log (log (log k)))
      atTop (nhds 0) := by
  apply limit_of hs
  intro k ht hk hl
  obtain ⟨hu,hv⟩ := worst_interval ht hk hl (mark k)
  have hh := tol_lower hl
  unfold tol at *
  constructor <;> linarith only [hu,hv,hh]

theorem implicit_limit (hs : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => let M := scaled (worst (q k)) k (mark k)
      M+log M-log (log k)) atTop (nhds 0) := by
  apply limit_of hs
  intro k ht hk hl
  obtain ⟨_,hu,hv⟩ := worst_implicit ht hk hl (mark k)
  have hh := (unit_small (positive hk) hl).trans (tol_lower hl)
  have hx := unit_nonneg (positive hk)
  constructor <;> linarith only [hu,hv,hh,hx]

end Directions.Critical.ComplexGap.Separate
