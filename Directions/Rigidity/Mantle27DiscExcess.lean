module

public import Directions.Rigidity.Mantle27DiscVary

/-!
# Vanishing of the positive part of the excess potential
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

def scale (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_le (n : ℕ) : scale n ≤ 1 := by
  rw [scale,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem scale_zero : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def inLimit (ν : Measure ℂ) (e : ℝ) (z : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ probe r ν z < e+δ

omit [IsFiniteMeasure ν] in
theorem Optimum.ae_limit [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hb : BoundedMass μ) (hμ : LowerEnergy μ c) :
    ∀ᵐ z ∂μ.restrict K, inLimit ν e z := by
  have hh := ae_all_iff.mpr (fun n => h.ae_cross hb hμ (scale_pos n))
  filter_upwards [hh] with z hz δ hδ
  obtain ⟨n,hn⟩ := (scale_zero.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨r,hr,hq⟩ := hz n
  exact ⟨r,hr,hq.trans (add_lt_add_right hn _)⟩

omit [IsFiniteMeasure ν] in
theorem Optimum.ae_self [IsProbabilityMeasure ν] (h : Optimum K ν e) :
    ∀ᵐ z ∂ν, inLimit ν e z := by
  have hh := h.ae_limit h.bounded h.lower
  rwa [Measure.restrict_eq_self_of_ae_mem h.carried] at hh

def over (r : ℝ) (ν : Measure ℂ) (e : ℝ) (z : ℂ) := max 0 (probe r ν z - e)

theorem over_int (hb : BoundedMass ν) (hr : 0 < r) : Integrable (over r ν e) ν :=
  (integrable_const (0:ℝ)).sup ((probe_int hb hb hr).sub (integrable_const e))

theorem inLimit.tendsto (h : inLimit ν e z) (hb : BoundedMass ν) :
    Tendsto (fun n => over (scale n) ν e z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨r,hr,ht⟩ := h δ hδ
  filter_upwards [scale_zero.eventually (gt_mem_nhds hr)] with n hn
  rw [Real.dist_eq,sub_zero,over,abs_of_nonneg (le_max_left _ _),max_lt_iff]
  exact ⟨hδ,by linarith only [ht,probe_mono hb (scale_pos n) hn.le z]⟩

omit [IsFiniteMeasure ν] in
theorem Optimum.over_zero [IsProbabilityMeasure ν] (h : Optimum K ν e) :
    Tendsto (fun n => ∫ z, over (scale n) ν e z ∂ν) atTop (𝓝 0) := by
  rw [← integral_zero ℂ ℝ (μ := ν)]
  apply tendsto_integral_of_dominated_convergence (over 1 ν e)
    (fun n => (over_int h.bounded (scale_pos n)).aestronglyMeasurable)
    (over_int h.bounded zero_lt_one)
  · intro n
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,over,abs_of_nonneg (le_max_left _ _)]
    exact max_le_max le_rfl (sub_le_sub_right (probe_mono h.bounded (scale_pos n) (scale_le n) z) _)
  exact h.ae_self.mono (fun _ hz => hz.tendsto h.bounded)

end Disc

end Directions.Mantle
