module

public import Directions.Rigidity.BandGapDifferentiateRight

/-!
# A countable rational test for right-continuous normalized errors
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

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}


abbrev PosRat := {q : ℚ // (0:ℝ) < q}

def ratVal (q : PosRat) := (q.val : ℝ)

def RatioTest (F M : ℝ → ℝ) :=
  ∀ e : PosRat, ∃ d : PosRat, ∀ q : PosRat, ratVal q < ratVal d →
    |F (ratVal q)| ≤ ratVal e * M (ratVal q)

theorem ratio_test_of_limit (hm : PositiveNear M)
    (h : Tendsto (fun r => F r/M r) (𝓝[>] 0) (𝓝 0)) : RatioTest F M := by
  intro e
  have hh := (Metric.tendsto_nhds.mp h (ratVal e) e.property).and hm
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (show 0 < δ from hδ)
  refine ⟨⟨d,hd⟩,fun q hq => ?_⟩
  obtain ⟨hr,hp⟩ := he (show ratVal q ∈ Set.Ioo 0 δ from ⟨q.property,hq.trans hd'⟩)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp] at hr
  exact ((div_lt_iff₀ hp).mp hr).le

theorem extend_ratio_test (hr : 0 < r) (hd : r < h)
    (hf : Tendsto F (𝓝[>] r) (𝓝 (F r))) (hm : Tendsto M (𝓝[>] r) (𝓝 (M r)))
    (he : ∀ q : PosRat, ratVal q < h → |F (ratVal q)| ≤ t*M (ratVal q)) :
    |F r| ≤ t*M r := by
  by_contra! hu
  have hg := (hf.abs.sub (hm.const_mul t)).eventually_const_lt (sub_pos.mpr hu)
  obtain ⟨δ,hδ,ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show r < δ from hδ) hd)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
  exact (he ⟨q,hr.trans hq⟩ h₂).not_gt (sub_pos.mp (ha (show (q:ℝ) ∈ Set.Ioo r δ from ⟨hq,h₁⟩)))

end BandGap

end Directions
