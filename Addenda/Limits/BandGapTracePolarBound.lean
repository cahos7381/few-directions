module

public import Addenda.Limits.BandGapTracePolarPatch

/-!
# A uniform logarithmic estimate for the image measure inside an inverse chart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}

variable {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} {n : ℕ}
open scoped ContDiff

variable {φ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}


theorem neglog_scale {X Y : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hb : Y ≤ L*X) :
    neglog (δ+X) ≤ Real.log L + neglog (δ+Y) := by
  have hp : 0 < L := one_pos.trans_le hL
  have h₁ : δ + Y ≤ L * (δ+X) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hδ.le hL) hb
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul hp.ne' (by positivity)] at h₂
  refine max_le (add_nonneg (Real.log_nonneg hL) (neglog_nonneg _)) ?_
  exact le_trans (by linarith only [h₂] : -(Real.log (δ+X)) ≤ Real.log L + -(Real.log (δ+Y)))
    (add_le_add le_rfl (le_max_right ..))

theorem polar_target_bound [IsFiniteMeasure μ] (hc : IsCompact E) (hb : ∀ p ∈ E, ‖p‖ ≤ 1)
    (hf : Measurable f) (hl : uniformLight μ E) (ht : uniformTrace μ E f)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hM : 0 < M) (hH : 0 ≤ H) (hL : 1 ≤ L)
    (hg : Measurable h) (hq : ∃ u : ℂ → ℂ, squareApprox u ∧
      (∀ z ∈ Q 4, ‖u z‖ ≤ H) ∧ ∀ p ∈ E, ‖f p + u p‖ ≤ L * ‖h p-c‖) :
    negativeLogMass ((μ.restrict E).map h) c ≤ ENNReal.ofReal
      (μ.real E * Real.log L + halfBound 2 (M+1+0+(H+1+1))/(2*diskArea)) := by
  obtain ⟨u,hu,hu',he⟩ := hq
  obtain ⟨v,hv,hv',ha⟩ := square_field_trim hu
  have hw (z : ℂ) (hz : z ∈ Q 4) : ‖v z‖ ≤ H := by rw [ha z hz]; exact hu' z hz
  have hf' : Measurable (fun p => f p + v p) := hf.add hv
  apply damped_neg_fatou hg
  intro δ hδ
  have hd := square_field_bound hc hb hf hl ht hm hv' hv hw
    (by simp : ‖(0:ℂ)‖ ≤ 0) (by positivity) hδ
  rw [mul_comm,← le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) disk_area_pos)] at hd
  refine le_trans ?_ (add_le_add (le_refl (μ.real E * Real.log L)) hd)
  have ho : IntegrableOn (fun _ : ℂ => Real.log L) E μ := (integrable_const _).integrableOn
  have hi := (damped_neg_integrable μ hf' (0:ℂ) hδ).integrableOn (s := E)
  rw [← smul_eq_mul,← setIntegral_const,← integral_add ho hi]
  apply setIntegral_mono_on (damped_neg_integrable μ hg c hδ).integrableOn
    (ho.add hi) hc.measurableSet
  intro p hp
  change neglog (δ+‖h p-c‖) ≤ Real.log L + neglog (δ+‖f p+v p-0‖)
  rw [sub_zero,ha p (unit_in_square (hb p hp))]
  exact neglog_scale hδ hL (norm_nonneg _) (norm_nonneg _) (he p hp)

end BandGap

end Directions
