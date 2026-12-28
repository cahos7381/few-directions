module

public import Directions.Rigidity.Mantle27Stable

/-!
# Continuity of the extremal energy off the real axis
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

variable {ε : ℝ}

theorem field_near (hc : Continuous F) (B : ℝ) (z : ℂ) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ x : ℂ, ‖x‖ ≤ B → ‖externalAt F w x-externalAt F z x‖ ≤ ε := by
  have ht : ∀ᶠ w in 𝓝 z, ∀ x ∈ Metric.closedBall (0:ℂ) B,
      ‖externalAt F w x-externalAt F z x‖ ≤ ε := by
    apply compact_eventually (p := fun a : ℂ × ℂ =>
      ‖externalAt F a.2 a.1 - externalAt F z a.1‖ ≤ ε) (isCompact_closedBall _ _)
    intro x _
    have hm : Continuous (fun a : ℂ × ℂ =>
        ‖externalAt F a.2 a.1 - externalAt F z a.1‖) := by
      unfold externalAt project
      fun_prop
    apply ((hm.tendsto (x,z)).eventually (gt_mem_nhds (by simpa using he :
      ‖externalAt F z x-externalAt F z x‖ < ε))).mono
    exact fun _ hh => hh.le
  simpa using ht

theorem logDistance_near (hz : z.im ≠ 0) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 z, w.im ≠ 0 ∧ ∀ p q : ℂ,
      ‖logDistance (project w) p q - logDistance (project z) p q‖ ≤ ε := by
  have hp := abs_pos.mpr hz
  have ht := (Complex.continuous_im.abs.tendsto z).eventually
    (lt_mem_nhds (half_lt_self hp))
  filter_upwards [ht,Metric.ball_mem_nhds z (mul_pos he (half_pos hp))] with w hw hd
  rw [Metric.mem_ball,dist_eq_norm] at hd
  refine ⟨abs_pos.mp ((half_pos hp).trans hw),fun p q => ?_⟩
  exact (chart_log_bound (half_pos hp) hw.le (half_le_self hp.le) _ _).trans
    ((div_le_iff₀ (half_pos hp)).mpr hd.le)

theorem Landscape.stable (hl : Landscape μ A D b B F r) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (he : ∀ p q, ‖logDistance (project w) p q - logDistance (project z) p q‖ ≤ ε)
    (he' : ∀ x, ‖x‖ ≤ B → ‖externalAt F w x-externalAt F z x‖ ≤ ε) :
    ‖landscapeValue μ A D F r w-landscapeValue μ A D F r z‖ ≤ ε*variationMass μ := by
  have hi := hl.law.nonreal_log hw
  have hj := hl.law.nonreal_log hz
  obtain ⟨f,hf,hf'⟩ := hl.winner hi
  obtain ⟨g,hg,hg'⟩ := hl.winner hj
  have hs (v : ℂ → ℝ) (hv : Fraction μ v) :
      ‖projectedScore μ A D F w v - projectedScore μ A D F z v‖ ≤ ε*variationMass μ :=
    (hl.surface hi).stable (hl.surface hj) hv (ae_of_all _ fun _ => he _ _)
      (hl.law.bounded.mono he')
  have h₁ := hs f hf.fraction
  have h₂ := hs g hg.fraction
  rw [Real.norm_eq_abs,abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.2,h₂.1,hf',hg',hl.best hj hf,hl.best hi hg]

theorem Landscape.continuousAt (hl : Landscape μ A D b B F r) (hz : z.im ≠ 0) :
    ContinuousAt (landscapeValue μ A D F r) z := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < variationMass μ + 1 := by unfold variationMass; positivity
  have hs := div_pos he hp
  filter_upwards [logDistance_near hz hs,field_near hl.field B z hs] with w hw hf
  rw [dist_eq_norm]
  exact (hl.stable hz hw.1 hw.2 hf).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one _) hs).trans_eq (div_mul_cancel₀ _ hp.ne'))

end Directions.Mantle
