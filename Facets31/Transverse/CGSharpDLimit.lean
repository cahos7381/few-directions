/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDMin

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Uniform second terms, including templates varying with the size. -/

open IntermediateField Real

variable {d : ℕ} {q : ℕ → ℂ} {v : ℕ → Fin d → ℂ}

theorem estimate.limit {a b : ℝ} {e : ℕ → ℕ}
    (h : ∀ᶠ k : ℕ in atTop, estimate d k (e k) a b) :
    Tendsto (fun k : ℕ => (e k:ℝ)*log k/k-main d (log (log k))) atTop (nhds 0) := by
  have hl : Tendsto (fun k : ℕ => a*d/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Fibres.loglog_top
  have hu : Tendsto (fun k : ℕ => b*d/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Fibres.loglog_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hl.neg) hu
  · filter_upwards [h] with k hk
    linarith only [hk.1]
  filter_upwards [h] with k hk
  linarith only [hk.2]

theorem estimate.moving {a b : ℝ} {D e : ℕ → ℕ}
    (h : ∀ᶠ k : ℕ in atTop, 1≤D k ∧ estimate (D k) k (e k) a b) :
    Tendsto (fun k : ℕ => ((e k:ℝ)*log k/k-main (D k) (log (log k)))/(D k:ℝ))
      atTop (nhds 0) := by
  have hl : Tendsto (fun k : ℕ => a/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Fibres.loglog_top
  have hu : Tendsto (fun k : ℕ => b/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Fibres.loglog_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hl.neg) hu
  · filter_upwards [h] with k hk
    have hd : 0<(D k:ℝ) := Nat.cast_pos.mpr hk.1
    have ht := hk.2.1
    rw [le_div_iff₀ hd]
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  filter_upwards [h] with k hk
  have hd : 0<(D k:ℝ) := Nat.cast_pos.mpr hk.1
  have ht := hk.2.2
  rw [div_le_iff₀ hd]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem large (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, 2≤k ∧ 64≤log (log k) ∧ (d:ℝ)^2≤log k := by
  have hu : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (eventually_ge_atTop 2).and ((Fibres.loglog_top.eventually (eventually_ge_atTop 64)).and
    (hu.eventually (eventually_ge_atTop _)))

variable (hd : 1≤d)
  (h : ∀ᶠ k : ℕ in atTop, Transcendental ℚ (q k) ∧ LinearIndependent ℚ⟮q k⟯ (v k))
  (mark : ℕ → Bool)

include hd h

theorem escape_limit :
    Tendsto (fun k : ℕ => (minimum (fun A => (missed A (q k) (v k)).card) k (mark k):ℝ)*
      log k/k-main d (log (log k))) atTop (nhds 0) := by
  apply estimate.limit (a:=16) (b:=18)
  filter_upwards [large d,h] with k hk hh
  exact escape_estimate hd hk.1 hk.2.1 hk.2.2 hh.1 hh.2 (mark k)

theorem joint_limit :
    Tendsto (fun k : ℕ => (minimum (fun A => joint A (q k) (v k)) k (mark k):ℝ)*
      log k/k-main d (log (log k))) atTop (nhds 0) := by
  apply estimate.limit (a:=16) (b:=28)
  filter_upwards [large d,h] with k hk hh
  exact joint_estimate hd hk.1 hk.2.1 hk.2.2 hh.1 hh.2 (mark k)

theorem direction_limit :
    Tendsto (fun k : ℕ => (Fibres.leastExcess (template (q k) (v k)) k (mark k):ℝ)*
      log k/k-main d (log (log k))) atTop (nhds 0) := by
  apply estimate.limit (a:=16) (b:=28)
  filter_upwards [large d,h] with k hk hh
  exact direction_estimate hd hk.1 hk.2.1 hk.2.2 hh.1 hh.2 (mark k)

end Directions.Critical.ComplexGap.SharpD
