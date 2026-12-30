/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankPin

/-!
# Unit growth at both ends and a single affine change on each finite plane
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {x u τ v : ℤ → ℝ} {a b : ℝ}

theorem uncentered (h : Tendsto (avg u) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => u n/(n:ℝ)) atTop (𝓝 a) := by
  have h' := h.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (u 0))
  rw [mul_zero,add_zero] at h'
  apply h'.congr'
  filter_upwards with n
  unfold avg
  ring

theorem Slope.two_sided (h : Slope u a) :
    Tendsto (fun i : ℤ => u i/(i:ℝ)) cofinite (𝓝 a) := by
  intro E he
  have hp := (uncentered h.1).eventually he
  have hm := (uncentered h.2).eventually he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and hm)
  apply eventually_cofinite.mpr
  apply (Set.finite_Icc (-(N:ℤ)) (N:ℤ)).subset
  intro i hi
  change ¬ u i/(i:ℝ) ∈ E at hi
  rw [Set.mem_Icc]
  by_contra! hn
  rcases lt_or_ge i 0 with hl|hl
  · have h' := (hN (-i).toNat (by omega)).2
    change turn u ((-i).toNat)/(↑(-i).toNat:ℝ) ∈ E at h'
    rw [turn,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega),neg_neg,
      Int.cast_neg,neg_div_neg_eq] at h'
    exact hi h'
  have h' := (hN i.toNat (by omega)).1
  change u i.toNat/(↑i.toNat:ℝ) ∈ E at h'
  rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg hl] at h'
  exact hi h'

theorem Slope.normalize (h : Slope u a) (ha : 0 < a) :
    Tendsto (fun i : ℤ => (u i/a)/(i:ℝ)) cofinite (𝓝 1) := by
  have hm := h.two_sided.div_const a
  rw [div_self ha.ne'] at hm
  apply hm.congr'
  filter_upwards with i
  exact div_right_comm _ _ _

theorem Calibrated.crossing (h : Calibrated x u τ v a b) (he : Intercepts d x u τ) :
    Intercepts d (fun i => -v i) (fun i => u i/a) (fun j => τ j/b) := by
  intro i k
  rw [← sub_div,he]
  have ha := h.positive.ne'
  have hb := h.clock.ne'
  field_simp
  linear_combination (τ (d.hit i k)) * h.horizontal k i

theorem Calibrated.chart (h : Calibrated x u τ v a b)
    {F : ℕ → Frame} {t X U : Clock} (hf : ChartLimit F t X U τ x u) :
    ∃ G : ℕ → Frame, ChartLimit G t X U
      (fun j => τ j/b) (fun i => -v i) (fun i => u i/a) := by
  have ha := h.positive.ne'
  have hb := h.clock.ne'
  have hx : (fun i => (b/a)*x i+(-v 0-(b/a)*x 0)) = (fun i => -v i) := by
    ext i
    field_simp
    linarith only [h.horizontal 0 i]
  have ht : (fun j => ((1/a)/(b/a))*τ j) = (fun j => τ j/b) := by
    ext j
    field_simp
  have hu : (fun i => (1/a)*u i) = (fun i => u i/a) := by
    ext i
    ring
  have hh := hf.rescale (div_ne_zero hb ha) (div_ne_zero one_ne_zero ha)
    (-v 0-(b/a)*x 0)
  rw [hx,ht,hu] at hh
  exact ⟨_,hh⟩

end Directions.BandGap.Lift.Rank

