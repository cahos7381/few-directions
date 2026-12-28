module

public import Directions.Rigidity.BandGapSightLine

/-!
# Small target neighborhoods and exact window limits at a flat angle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}


theorem flat_window [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : FlatAngle γ v) (ht : 0 < t) :
    Tendsto (massRatio (window γ v) t) (𝓝[>] 0) (𝓝 t) := by
  have hu := (hf.2 t ht true).add (hf.2 t ht false)
  rw [show t/2+t/2=t by ring] at hu
  exact hu.congr' (Eventually.of_forall fun r => by
    simp only [massRatio,← add_div,window_split γ v (t*r)])

theorem flat_observer [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : FlatAngle γ v) (ht : 0 < t) (hp : ObserverNormal μ γ v p ρ)
    (I : XInterval) :
    Tendsto (fun r => totalWindow (observerWindow μ p I v) (t*r) / window γ v r)
      (𝓝[>] 0) (𝓝 (ρ.real (xTube I)*t)) := by
  have ha := total_density hf.1 (hp I)
  unfold TotalDensity at ha
  refine ((ha.comp (radius_change ht)).mul (flat_window hf ht)).congr' ?_
  filter_upwards [(radius_change ht).eventually hf.1] with r hr
  rw [Function.comp_apply,massRatio,div_mul_div_cancel₀ hr.ne']

theorem small_tube [IsFiniteMeasure ρ] (hd : XDiffuse ρ) (x : ℝ) (ht : 0 < t) :
    ∃ I, x ∈ xInterval I ∧ ρ.real (xTube I) < t := by
  have ha : ρ.map Complex.re {x} < ENNReal.ofReal t := by
    rw [Measure.map_apply measurable_re (measurableSet_singleton _)]
    change ρ {z | z.re = x} < _
    rw [hd x]
    exact ENNReal.ofReal_pos.mpr ht
  obtain ⟨U,hU,ho,he⟩ := Set.exists_isOpen_lt_of_lt _ _ ha
  obtain ⟨I,hI,hi⟩ := x_interval_inside (ho.mem_nhds (hU (Set.mem_singleton x)))
  have hu := (measure_mono hi).trans_lt he
  rw [xInterval,Measure.map_apply measurable_re measurableSet_Ioo] at hu
  exact ⟨I,hI,(ENNReal.toReal_lt_toReal (measure_ne_top ρ _) ENNReal.ofReal_ne_top).mpr hu |>.trans_eq
    (ENNReal.toReal_ofReal ht.le)⟩

end BandGap

end Directions
