module

public import Directions.Rigidity.Mantle27DiscExcess

/-!
# Lower bounds of every clipped potential on the support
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

open BandGap

def under (r : ℝ) (ν : Measure ℂ) (e : ℝ) (z : ℂ) := max 0 (e - probe r ν z)

theorem under_int (hb : BoundedMass ν) (hr : 0 < r) : Integrable (under r ν e) ν :=
  (integrable_const (0:ℝ)).sup ((integrable_const e).sub (probe_int hb hb hr))

theorem deficits (hb : BoundedMass ν) (hr : 0 < r) (ht : r ≤ t) (e : ℝ) (z : ℂ) :
    under t ν e z ≤ (e-probe r ν z) + over r ν e z := by
  rw [under,over,max_le_iff]
  have h := probe_mono hb hr ht z
  constructor
  · linarith only [le_max_right 0 (probe r ν z - e)]
  linarith only [h,le_max_left 0 (probe r ν z - e)]

omit [IsFiniteMeasure ν] in
theorem Optimum.under_le [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hr : 0 < r) (ht : r ≤ t) :
    (∫ z, under t ν e z ∂ν) ≤ ∫ z, over r ν e z ∂ν := by
  have hp := probe_int h.bounded h.bounded hr
  have ho := over_int (e := e) h.bounded hr
  have hi : Integrable (fun z => e - probe r ν z) ν := (integrable_const e).sub hp
  apply (integral_mono (under_int h.bounded (hr.trans_le ht)) (hi.fun_add ho)
    (deficits h.bounded hr ht e)).trans
  rw [integral_add hi ho,integral_sub (integrable_const e) hp,← energy_probe h.bounded h.bounded hr]
  simpa using add_le_add_left (sub_nonpos.mpr (h.lower r hr)) (∫ z, over r ν e z ∂ν)

omit [IsFiniteMeasure ν] in
theorem Optimum.lower_ae [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (ht : 0 < t) : ∀ᵐ z ∂ν, e ≤ probe t ν z := by
  have hu : (∫ z, under t ν e z ∂ν) ≤ 0 := by
    apply ge_of_tendsto h.over_zero
    filter_upwards [scale_zero.eventually (gt_mem_nhds ht)] with n hn
    exact h.under_le (scale_pos n) hn.le
  have hh : 0 ≤ under t ν e := fun _ => le_max_left _ _
  have hz := (integral_eq_zero_iff_of_nonneg hh (under_int h.bounded ht)).mp
    (le_antisymm hu (integral_nonneg hh))
  filter_upwards [hz] with z he
  exact sub_nonpos.mp ((le_max_right _ _).trans_eq he)

omit [IsFiniteMeasure ν] in
theorem Optimum.lower_live [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hz : z ∈ live ν) (t : ℝ) (ht : 0 < t) : e ≤ probe t ν z := by
  exact neg_le_neg_iff.mp (Fekete.live_subset (h.bounded.clipped_continuous ht).neg
    ((h.lower_ae ht).mono fun _ hx => neg_le_neg hx) hz)

omit [IsFiniteMeasure ν] in
theorem Optimum.live_compact (h : Optimum K ν e) : IsCompact (live ν) := by
  obtain ⟨B,hb⟩ := h.bounded
  apply (isCompact_closedBall (0:ℂ) B).of_isClosed_subset (live_closed ν)
  intro x hx
  simpa using Fekete.live_subset continuous_norm hb hx

end Disc

end Directions.Mantle
