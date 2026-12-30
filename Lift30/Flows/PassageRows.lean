/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageBuild
public import Lift30.Flows.FlowMeans

/-!
# Stationary rows and particle markings in local coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Flow Ω} {P : Ω → Profile} {R : Ω → CrossingRow}
  {p : Profile} {r : CrossingRow}


theorem Aligned.drift (h : Aligned p r) (hp : p.Ready) : r.HasDrift 0 := by
  intro ε hε
  have hh := Metric.tendsto_nhds.mp (hp.drifts 0) ε hε
  rw [eventually_cofinite] at hh
  obtain ⟨N,hN⟩ := (hh.image Int.natAbs).bddAbove
  refine ⟨(N:ℝ)+1,by positivity,?_⟩
  intro k hk
  have he : (N:ℝ) < |(k:ℝ)| := by linarith
  have hn : N < k.natAbs := by
    have hk' : (N:ℤ) < |k| := by exact_mod_cast he
    rwa [← Int.natCast_natAbs,Int.ofNat_lt] at hk'
  have hd : dist ((p.d.rank k 0:ℝ)/k) (p.σ 0) < ε := by
    by_contra h'
    exact hn.not_ge (hN (Set.mem_image_of_mem Int.natAbs h'))
  have hne : (k:ℝ) ≠ 0 := abs_pos.mp (by linarith)
  rw [Real.dist_eq] at hd
  rw [CrossingRow.error,h.v,h.rank,Profile.V,Int.cast_zero,zero_sub]
  rw [show -(p.d.rank k 0:ℝ) - (k:ℝ)* -(p.σ 0) =
      -(((p.d.rank k 0:ℝ)/k - p.σ 0)*k) by rw [sub_mul,div_mul_cancel₀ _ hne];ring,
    abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_right hd.le (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem Rows.stationary (h : Rows μ P R) (hr : LocalRowLaw F μ P) : StationaryRow μ R := by
  obtain ⟨_,_,e⟩ := hr.represents
  refine ⟨h.v,fun i k => (show Measurable (fun l : ℤ => (l:ℝ)) from .of_discrete).comp
    (h.rank i k),?_,h.aligns.mono (fun x hx => hx.drift (e.ready x)),?_⟩
  · filter_upwards [hr.input,h.aligns] with x hx ha
    rw [ha.v]
    exact hx.speed 0
  intro i
  have ht := hr.stationary.root 0 i
  refine ⟨_,ht,?_⟩
  filter_upwards [e.shifts 0 i,h.aligns,ht.quasiMeasurePreserving.ae h.aligns] with x hx ha hb
  have ha' := e.ready x
  have hb' := e.ready (F.root x 0 i)
  rw [ha.v,hb.v,Profile.V,Profile.V,hx.sigma ha' hb',add_zero]
  refine ⟨rfl,fun k => ?_⟩
  have hh := hx.ranks k (i+0)
  rw [hx.space ha' hb',add_zero] at hh
  rw [ha.rank,hb.rank]
  simpa only [zero_add] using hh

end Directions.BandGap.Lift.Passage
