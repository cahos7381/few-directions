module

public import Directions.Rigidity.JamisonDiscGreen
public import Directions.Rigidity.JamisonBandGapSurface
public import Directions.Rigidity.JamisonLevelReduction

/-!
# A positive level contains a compact piece with room for a holomorphic neighborhood
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Oasis

open Filter MeasureTheory Set Metric BandGap Mantle.Disc
open scoped Classical Topology
variable {μ ν ω ρ η : Measure ℂ} {K D S : Set ℂ} {c e b r C R B : ℝ}
    {a x z w : ℂ} {F : ℂ → ℂ}


def levelSet (μ : Measure ℂ) (F : ℂ → ℂ) (c : ℝ) : Set ℂ :=
  live μ ∩ (fun z => planeLog μ z - (F z).re) ⁻¹' {c}

theorem closed_level (h : SurfaceData μ) (hf : ∀ z ∈ live μ, AnalyticAt ℂ F z) :
    IsClosed (levelSet μ F c) := by
  have hc : ContinuousOn F (live μ) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  exact (h.continuous.continuousOn.sub (continuous_re.comp_continuousOn hc)).preimage_isClosed_of_isClosed
    (live_closed _) isClosed_singleton

theorem local_piece (h : SurfaceData μ) (hf : ∀ z ∈ live μ, AnalyticAt ℂ F z)
    (hm : ¬ ∀ᵐ z ∂μ, planeLog μ z - (F z).re ≠ c) :
    ∃ (K : Set ℂ) (a : ℂ) (r : ℝ), IsCompact K ∧ 0<μ K ∧ 0<r ∧
      K ⊆ closedBall a r ∧ AnalyticOnNhd ℂ F (closedBall a (4*r)) ∧
      ∀ z ∈ K, planeLog μ z - (F z).re = c := by
  let S := levelSet μ F c
  have hs : IsClosed S := closed_level h hf
  have hn : μ S ≠ 0 := by
    intro hz
    apply hm
    filter_upwards [live_ae μ,measure_eq_zero_iff_ae_notMem.mp hz] with x hx hy he
    exact hy ⟨hx,he⟩
  have : NeZero (μ.restrict S) := ⟨mt Measure.restrict_eq_zero.mp hn⟩
  obtain ⟨a,ha,hx⟩ := ((ae_restrict_mem (μ:=μ) hs.measurableSet).and
    (live_ae (μ.restrict S))).exists
  obtain ⟨r,hr,hF⟩ := nhds_basis_closedBall.eventually_iff.mp (hf a ha.1).eventually_analyticAt
  have hr' : 0<r/4 := by positivity
  refine ⟨closedBall a (r/4) ∩ S,a,r/4,(isCompact_closedBall _ _).inter_right hs,
    ?_,hr',inter_subset_left,?_,fun _ hz => hz.2.2⟩
  · rw [← Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact (hx _ hr').trans_le (measure_mono ball_subset_closedBall)
  rw [show 4*(r/4)=r by ring]
  exact hF

end Oasis

end Directions
