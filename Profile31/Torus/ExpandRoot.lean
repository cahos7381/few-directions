/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Metric Topology

/-- A zero of a holomorphic function persists in a jointly continuous family,
as long as the function is not identically zero near that zero. -/
theorem root_stable {E : Type*} [TopologicalSpace E] {w : E} {s : ℂ} {G : E → ℂ → ℂ}
    (hc : Continuous (Function.uncurry G)) (hd : ∀ v : E, Differentiable ℂ (G v))
    (h : G w s = 0) (hn : ¬ ∀ᶠ t in 𝓝 s, G w t = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ v in 𝓝 w, ∃ t, ‖t-s‖ < r ∧ G v t = 0 := by
  have hp := ((hd w).analyticAt s).eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  obtain ⟨ε,hε,hne⟩ := Metric.mem_nhdsWithin_iff.mp hp
  obtain ⟨ρ,hρ,hlt⟩ := exists_between (lt_min hr hε)
  have hb (z : ℂ) (hz : z ∈ sphere s ρ) : G w z ≠ 0 := by
    apply hne
    exact ⟨mem_ball.mpr ((mem_sphere.mp hz).trans_lt (lt_min_iff.mp hlt).2),
      ne_of_mem_sphere hz hρ.ne'⟩
  let D := {p : E × ℂ | ‖G p.1 s‖ < ‖G p.1 p.2‖}
  have hop : IsOpen D :=
    isOpen_lt (hc.comp (continuous_fst.prodMk continuous_const)).norm hc.norm
  have hD : ({w} : Set E) ×ˢ sphere s ρ ⊆ D := by
    rintro ⟨v,z⟩ ⟨hv,hz⟩
    change v = w at hv
    subst v
    change ‖G w s‖ < ‖G w z‖
    rw [h,norm_zero]
    exact norm_pos_iff.mpr (hb z hz)
  obtain ⟨V,U,hV,_,hw,hU,hVU⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere s ρ) hop hD
  filter_upwards [hV.mem_nhds (hw (Set.mem_singleton w))] with v hv
  by_contra! hzero
  have hf : ∀ t ∈ closure (ball s ρ), G v t ≠ 0 := by
    intro t ht
    apply hzero t
    rw [←dist_eq_norm]
    exact (mem_closedBall.mp (closure_ball_subset_closedBall ht)).trans_lt (lt_min_iff.mp hlt).1
  have hs : s ∈ closure (ball s ρ) := subset_closure (mem_ball_self hρ)
  have hm : DiffContOnCl ℂ (G v)⁻¹ (ball s ρ) :=
    ((hd v).differentiableOn.inv hf).diffContOnCl
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨s,mem_ball_self hρ⟩ hm
  have hzl := hf z (frontier_subset_closure hz)
  rw [frontier_ball s hρ.ne'] at hz
  have hu : ‖G v s‖ < ‖G v z‖ := hVU (show (v,z) ∈ V ×ˢ U from ⟨hv,hU hz⟩)
  have hle : ‖(G v s)⁻¹‖ ≤ ‖(G v z)⁻¹‖ := hmax hs
  rw [norm_inv,norm_inv] at hle
  exact not_lt_of_ge hle ((inv_lt_inv₀ (norm_pos_iff.mpr hzl)
    (norm_pos_iff.mpr (hf _ hs))).mpr hu)

end ComplexGap


end Directions.Critical
