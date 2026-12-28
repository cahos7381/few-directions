module

public import Directions.Rigidity.TideUniform
public import Directions.Rigidity.JamisonGridIntegral
public import Directions.Rigidity.Mantle27BoxWitness
public import Directions.Rigidity.JamisonBandGapSmooth

/-!
# Uniformly light compact sets of logarithmic minima have zero mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff

open Filter MeasureTheory Set Metric BandGap
open scoped Classical Topology ENNReal
variable {μ ν : Measure ℂ} {K E S : Set ℂ} {n k : ℕ} {c e r R M A : ℝ} {p z : ℂ}


theorem box_mass (hR : 0 < R) (hM : 0 < M) : WeakBoxMass R M :=
  weak_box_of_grid (C:=80*R+1) hR
    (fun _ hu hl hx hy => Lattice.all_meshes hR hu (by linarith only [hM]) hx hy hl)

theorem compact_minima [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hc : IsCompact E) (hl : uniformLight μ E) (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ p ∈ E, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) : μ E = 0 := by
  by_contra hp
  have hn : E.Nonempty := nonempty_of_measure_ne_zero hp
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := |B|+1
  have hR : 0 < R := by unfold R; positivity
  have hr : B < R := by unfold R; linarith only [le_abs_self B]
  obtain ⟨M,hM,hw⟩ := smooth_mass_witness hk hμ hc.isClosed hn hl hz hm hb hr
  have hd : 0 < μ.real E := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have ha : 0 < 2*diskArea*μ.real E :=
    mul_pos (mul_pos (by norm_num) disk_area_pos) hd
  exact (box_mass hR hM).excludes_total ha hw

end Wolff

end Directions
