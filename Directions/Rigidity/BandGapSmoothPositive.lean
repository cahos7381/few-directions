module

public import Directions.Rigidity.BandGapSmoothSquare

/-!
# Square and positive mass chosen independently of the gradient threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D M δ ε d : ℝ}
variable {E : Set ℂ}

variable {K : Set ℂ}


theorem smooth_mass_positive [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsCompact E) (hp : 0 < μ E) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) :
    ∃ R M a : ℝ, 0 < R ∧ 0 < M ∧ 0 < a ∧ ∀ δ : ℝ, 0 < δ →
      ∃ u : ℂ → ℝ, ContDiff ℝ 2 u ∧ (∀ z ∈ Wolff.Q R, 0 ≤ Wolff.lap u z) ∧
        (∀ z ∈ Wolff.Q R, |Wolff.dx u z| ≤ M) ∧ (∀ z ∈ Wolff.Q R, |Wolff.dy u z| ≤ M) ∧
        a ≤ ∫ z in Wolff.Q R ∩
          {z | |Wolff.dx u z| < δ ∧ |Wolff.dy u z| < δ}, Wolff.lap u z := by
  have hn := nonempty_of_measure_ne_zero hp.ne'
  obtain ⟨B,hb⟩ := hc.isBounded.exists_norm_le
  obtain ⟨z,hz'⟩ := hn
  have hB := (norm_nonneg z).trans (hb z hz')
  have hr : B < B+1 := by linarith
  obtain ⟨M,hM,hu⟩ := smooth_mass_witness hk hμ hc.isClosed ⟨z,hz'⟩ hl hz hm hb hr
  have he : 0 < μ.real E := ENNReal.toReal_pos hp.ne' (measure_ne_top μ E)
  have hd := disk_area_pos
  refine ⟨B+1,M,2*diskArea*μ.real E,by positivity,hM,by positivity,fun δ hδ => ?_⟩
  obtain ⟨u,hs,hΔ,hx,hy,_,_,ha⟩ := hu δ hδ
  exact ⟨u,hs,fun z _ => hΔ z,fun z _ => hx z,fun z _ => hy z,ha⟩

end BandGap

end Directions
