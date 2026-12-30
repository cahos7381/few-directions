module

public import Addenda.Limits.BandGapTraceWeighted

/-!
# A constant trace on a compact set of uniform density decay forces zero mass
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


theorem trace_bound_box [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (he : 0 < ε) (hb : ∀ z, ‖softGradient μ ε E z‖ ≤ M)
    (hc : ‖c‖ ≤ B) (z : ℂ) :
    let u := tracePotential μ ε E c
    |dx u z| ≤ M+B ∧ |dy u z| ≤ M+B := by
  apply max_le_iff.mp
  exact (trace_potential_partial hk hμ he E c z).trans
    ((norm_sub_le _ _).trans (add_le_add (hb z) hc))

theorem compact_trace_constant [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hc : IsCompact E)
    (hl : uniformLight μ E) (ht : uniformTrace μ E (fun _ => c)) : μ E = 0 := by
  by_contra hp
  have hn := nonempty_of_measure_ne_zero hp
  obtain ⟨B,hb⟩ := hc.isBounded.exists_norm_le
  obtain ⟨M,hM,hm⟩ := trace_gradient_bound hc.isClosed hn hl ht
  let R := |B|+1
  have hR : 0 < R := by unfold R; positivity
  have hd : 0 < μ.real E := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have ha := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) disk_area_pos) hd
  obtain ⟨t,ht',hq⟩ := box_mass hR (show 0 < M+‖c‖ by positivity) _ ha
  have hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨ε,he,hs⟩ := (hi.and (trace_gradient_ball hl ht ht')).exists
  let u := tracePotential μ ε E c
  have hu : ContDiff ℝ 2 u := trace_potential_smooth hk hμ he.1 E c
  have hv := trace_bound_box hk hμ he.1 (hm ε he.1) (le_refl ‖c‖)
  have hw := hq u hu (fun z _ => trace_potential_positive hk hμ he.1 E c z)
    (fun z _ => (hv z).1) (fun z _ => (hv z).2)
  apply hw.not_ge
  rw [show lap u = lap (softPotential μ (s ε E)) from trace_potential_lap hk hμ he.1 E c]
  apply potential_lap_lower hk hμ he.1 hc.measurableSet
  intro p h₁ z h₂
  have h₃ : B + ε ≤ R := by unfold R; linarith only [le_abs_self B,he.2]
  have h₄ := (trace_potential_partial hk hμ he.1 E c z).trans_lt
    (hs p h₁ z (Metric.ball_subset_closedBall h₂))
  exact ⟨(lap_window_inclusion hb h₃ h₁ h₂).1,max_lt_iff.mp h₄⟩

end BandGap

end Directions
