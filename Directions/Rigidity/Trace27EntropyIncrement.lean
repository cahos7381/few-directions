module

public import Directions.Rigidity.Trace27EntropyDifferential

/-!
# Two-way mixed derivative limit and stability of edge signs
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

theorem square_at_zero {G : ℝ × ℝ → ℝ} {S : Set ℝ} (hG : Continuous G)
    (hs : S ∈ 𝓝 (G (0,0))) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 h,∀ s ∈ Icc 0 h,G (t,s) ∈ S := by
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhds_iff.mp (hG.continuousAt.preimage_mem_nhds hs)
  filter_upwards [Ioo_mem_nhdsGT hε] with h hh
  intro t ht s hs
  apply hδ
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  simpa [Real.dist_eq,abs_of_nonneg ht.1,abs_of_nonneg hs.1] using
    And.intro (ht.2.trans_lt hh.2) (hs.2.trans_lt hh.2)

theorem corner_limit (hu : ContDiff ℝ 2 u) (z v w : ℂ) :
    Tendsto (fun h => corner u z v w h / h^2) (𝓝[>] (0:ℝ))
      (𝓝 (partialAlong (partialAlong u v) w z)) := by
  rw [tendsto_def]
  intro S hs
  have hc := (mixed_cont hu v w).comp
    (show Continuous (fun p : ℝ×ℝ => z+v*p.1+w*p.2) by fun_prop)
  filter_upwards [square_at_zero (S := S) hc (by simpa using hs),self_mem_nhdsWithin] with h hl hh
  obtain ⟨t,ht,s,hg,he⟩ := mean_corner hu z v w hh
  rw [mem_preimage,← he]
  exact hl t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hg)

theorem mixed_commute (hu : ContDiff ℝ 2 u) (z : ℂ) : dy (dx u) z = dx (dy u) z := by
  exact tendsto_nhds_unique (corner_limit hu z 1 I)
    ((corner_limit hu z I 1).congr' (Eventually.of_forall fun h => by rw [corner_swap]))

theorem move_limit (hu : ContDiff ℝ 2 u) (z v w : ℂ) :
    Tendsto (fun h : ℝ => (u (z+w*h+v*h) - u (z+w*h))/h)
      (𝓝[>] (0:ℝ)) (𝓝 (partialAlong u v z)) := by
  rw [tendsto_def]
  intro S hs
  have hc := (partial_c1 hu v).continuous.comp
    (show Continuous (fun p : ℝ×ℝ => z+w*p.1+v*p.2) by fun_prop)
  filter_upwards [square_at_zero (S := S) hc (by simpa using hs),self_mem_nhdsWithin] with h hl hh
  obtain ⟨t,ht,he⟩ := mean_ray (hu.differentiable (by norm_num)) (z+w*h) v hh
  rw [mem_preimage,← he]
  exact hl h ⟨le_of_lt hh,le_rfl⟩ t (Ioo_subset_Icc_self ht)

theorem move_aligned (hu : ContDiff ℝ 2 u) (z v w : ℂ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, aligned (partialAlong u v z) (u (z+w*h)) (u (z+w*h+v*h)) := by
  have hlim := move_limit hu z v w
  rcases lt_trichotomy (partialAlong u v z) 0 with hl | he | hg
  · filter_upwards [hlim.eventually_lt_const hl,self_mem_nhdsWithin] with h ht hh
    exact ⟨fun k => False.elim (hl.not_gt k),fun _ =>
      (sub_neg.mp (by simpa using (div_lt_iff₀ hh).mp ht)).le⟩
  · rw [he]
    exact Eventually.of_forall (by simp [aligned])
  filter_upwards [hlim.eventually_const_lt hg,self_mem_nhdsWithin] with h ht hh
  exact ⟨fun _ => (sub_pos.mp ((div_pos_iff_of_pos_right hh).mp ht)).le,
    fun k => False.elim (hg.not_gt k)⟩

end Wolff
end Directions
