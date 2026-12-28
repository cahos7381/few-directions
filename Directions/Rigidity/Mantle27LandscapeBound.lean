module

public import Directions.Rigidity.Mantle27LandscapeShift

/-!
# Two-sided estimates for all small heights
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

variable {e : ℝ}

theorem Landscape.score_bounds (hl : Landscape μ A D b B F r)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) (hh : 0 < h)
    (hf : Capped μ A b f)
    (he : ∀ x, ‖x‖ ≤ B → ‖externalAt F (liftZ s h) x - externalAt F s x‖ ≤ h*e) :
    projectedScore μ A D F (liftZ s h) f ≤ projectedScore μ A D F s f + h*(e*μ.real univ) ∧
    projectedScore μ A D F s f ≤ projectedScore μ A D F (liftZ s h) f +
      h*((2*π*b)*slopeMean σ s h + e*μ.real univ) := by
  have h₀ := hl.surface (hl.law.real_log hv hs)
  have h₁ := hl.surface (hl.law.nonreal_log (liftZ_nonreal s hh))
  have hc := hl.shift hv hs hh
  have hpos : ∀ᵐ p ∂μ.prod μ, 0 ≤ edgeKernel s h p.1 p.2 :=
    ae_of_all _ fun _ => edgeKernel_nonneg hh _ _ _
  have hd := field_stable hf.fraction.box h₁.field h₀.field (hl.law.bounded.mono he)
  rw [Real.norm_eq_abs,abs_le] at hd
  unfold projectedScore heightAt
  rw [interact_shift h₀.kernel hc.kernel hc.changeKernel hf.fraction.box hf.fraction.box,
    interact_shift h₀.kernel hc.kernel hc.changeKernel hf.fraction.box hl.active.box,
    interact_shift h₀.kernel hc.kernel hc.changeKernel hf.fraction.box hl.retained.box]
  have hπ := mul_pos pi_pos hh
  constructor
  · have h₂ := interact_mono hc.kernel hpos hf.fraction hf.fraction hl.active hf.cap
    have h₃ := interact_nonneg hpos hf.fraction hl.retained
    linarith only [hd.2,mul_le_mul_of_nonneg_left h₂ hπ.le,mul_nonneg hπ.le h₃]
  have h₂ := interact_nonneg hpos hf.fraction hf.fraction
  have h₃ := edge_interact_le hv hs hh hf.fraction hl.active
  have h₄ := edge_interact_le hv hs hh hf.fraction hl.retained
  rw [hf.mass] at h₃ h₄
  linarith only [hd.1,mul_nonneg hπ.le h₂,mul_le_mul_of_nonneg_left h₃ hπ.le,
    mul_le_mul_of_nonneg_left h₄ hπ.le]

theorem Landscape.value_bounds (hl : Landscape μ A D b B F r)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) (hh : 0 < h)
    (he : ∀ x, ‖x‖ ≤ B → ‖externalAt F (liftZ s h) x - externalAt F s x‖ ≤ h*e) :
    liftedValue μ A D F r s h ≤ liftedValue μ A D F r s 0 + h*(e*μ.real univ) ∧
    liftedValue μ A D F r s 0 ≤ liftedValue μ A D F r s h +
      h*((2*π*b)*slopeMean σ s h + e*μ.real univ) := by
  have hi := hl.law.real_log hv hs
  have hj := hl.law.nonreal_log (liftZ_nonreal s hh)
  obtain ⟨f,hf,hf'⟩ := hl.winner hi
  obtain ⟨g,hg,hg'⟩ := hl.winner hj
  have h₁ := (hl.score_bounds hv hs hh hf he).2
  have h₂ := (hl.score_bounds hv hs hh hg he).1
  rw [hf'] at h₁
  rw [hg'] at h₂
  unfold liftedValue
  rw [show liftZ s 0 = s by simp [liftZ]]
  exact ⟨h₂.trans (add_le_add_left (hl.best hi hg) _),h₁.trans (add_le_add_left (hl.best hj hf) _)⟩

end Directions.Mantle
