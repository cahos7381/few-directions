/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankObservable

/-!
# From a stationary source to a largest gap and a physical profile
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Source

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Profile}

theorem shift (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready) (k : ℤ) :
    ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
      ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ i, (P (f^[n] ω)).σ i = (P ω).σ (n*k+i) := by
  obtain ⟨f,hf,hm⟩ := h.move (0,k)
  have he : ∀ᵐ ω ∂μ, ∀ i, (P (f ω)).σ i = (P ω).σ (k+i) := by
    filter_upwards [hr,hf.quasiMeasurePreserving.ae hr,hm] with ω hp hq hh
    obtain ⟨e,he⟩ := hh
    exact he.sigma hp hq
  refine ⟨f,hf,ae_all_iff.mpr ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,(hf.iterate n).quasiMeasurePreserving.ae he] with ω hw h' i
    simp only [iterate_succ_apply',h',hw,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem marks_law (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready) :
    MarkLaw μ (fun ω => (P ω).d) (fun ω => (P ω).x) := by
  refine ⟨h.marks,fun j i => (show Measurable (fun n : ℤ => (n:ℝ)) from .of_discrete).comp
    (h.rank j i),?_⟩
  intro k
  obtain ⟨f,hf,hm⟩ := h.move (0,k)
  refine ⟨f,hf,?_⟩
  filter_upwards [hr,hf.quasiMeasurePreserving.ae hr,hm] with ω hp hq hh i
  obtain ⟨e,he⟩ := hh
  have hs := he.space hp hq i
  refine ⟨by simpa only [hs] using (he.marks (k+i)).symm,?_⟩
  intro j
  have ht := he.ranks j (k+i)
  simp only [hs,zero_add] at ht
  omega

theorem space_law (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready)
    (ht : ∀ᵐ ω ∂μ, (P ω).Timed) :
    SpaceLaw μ (fun ω => (P ω).second) (fun ω => dial (P ω).θ) := by
  refine ⟨h.measurable_second,h.ratios.dial,?_⟩
  intro k
  obtain ⟨f,hf,hm⟩ := h.move (0,k)
  refine ⟨f,hf,?_⟩
  filter_upwards [hr,hf.quasiMeasurePreserving.ae hr,ht,hm] with ω hp hq ht' hh
  obtain ⟨e,he⟩ := hh
  exact ⟨congrArg dial he.unchanged,he.increments hp hq ht'⟩

variable [IsFiniteMeasure μ]

theorem timed (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready) :
    ∀ᵐ ω ∂μ, (P ω).Timed := by
  obtain ⟨f,hf,hs⟩ := h.shift hr 1
  obtain ⟨g,hg,hm⟩ := h.move (1,0)
  have hs' : ∀ᵐ ω ∂μ, ∀ n : ℕ, (P ω).σ n = (P (f^[n] ω)).σ 0 := by
    filter_upwards [hs] with ω hw n
    simp only [hw,mul_one,add_zero]
  have hx : ∀ᵐ ω ∂μ, (P ω).HasPeak := by
    have hh : ∀ᵐ ω ∂μ, ω ∈ (Set.univ : Set Ω) →
        ∃ e, ∀ i, (P ω).scale.le i e := by
      apply maximum_ae hg hf MeasurableSet.univ h.observable (h.measurable_sigma 0)
      · filter_upwards [hm] with ω hw _
        obtain ⟨e,he⟩ := hw
        refine ⟨Set.mem_univ _,?_⟩
        intro i j
        change (P (g ω)).θ i j < 1 ↔ (P ω).θ (i+1) (j+1) < 1
        rw [he.ratios i j]
        change (P ω).θ (1+i) (1+j) < 1 ↔ _
        rw [add_comm 1 i,add_comm 1 j]
      filter_upwards [hr,hs'] with ω hp he _
      exact ⟨_,_,Diagram.proper_of_movement hp.motion,hp.triangles,hp.drifts,hp.injective,he⟩
    exact hh.mono fun _ hw => hw (Set.mem_univ _)
  filter_upwards [hr,hx,hs',recurrent_drifts hf (h.measurable_sigma 0)] with ω hp he hs'' hw
  exact hp.calibrate he ((hw _ hs'').interleaved hp.injective)

end Directions.BandGap.Lift.Rank.Source
