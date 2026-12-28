module

public import Directions.Rigidity.MastSequence

/-!
# A genuine pencil on every real-centered disk inside the bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mast

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}
open Sail Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
variable {p : Polynomial ℝ} {N s t q : ℝ} {χ : Set ℂ}


theorem small_ball (h : |s|+t≤K) (hz : z ∈ Metric.closedBall (s:ℂ) t) :
    ‖z‖≤K := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  apply (norm_le_norm_sub_add z (s:ℂ)).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem make_pencil {V : ℂ → ℝ} (ht : 0<t) (hs : |s|+t≤K)
    (hw : ∃ M : ℝ, ∀ z ∈ Metric.sphere (s:ℂ) t, z.im≠0 → |V z|≤M*light z)
    (hf : ∀ v : ℂ, ‖v‖≤K → v.im≠0 → Family V v K) :
    Pencil V s t := by
  refine ⟨hw,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with h hh ht'
  have hh' : 0<h := hh
  have hv : liftZ s h ∈ Metric.closedBall (s:ℂ) t := by
    rw [Metric.mem_closedBall,dist_eq_norm,liftZ,add_sub_cancel_left,norm_mul,norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh']
    exact le_of_lt ht'
  obtain ⟨a,G,M,hu,hb,hl⟩ := hf _ (small_ball hs hv) (by simpa [liftZ] using hh'.ne')
  refine ⟨a,G,M,?_,?_,hl⟩
  · filter_upwards [hu] with i hi
    refine ⟨hi.1,fun z hz => hi.2.1 z (small_ball hs hz),hi.2.2.1,?_⟩
    intro z hz
    exact hi.2.2.2 z (small_ball hs (Metric.sphere_subset_closedBall hz))
  intro z hz
  exact hb z (small_ball hs (Metric.sphere_subset_closedBall hz))

variable [IsProbabilityMeasure μ]

theorem Samples.pencil (h : Samples Q H L J μ Λ S T U C α B)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (ht : 0<t) (hs : |s|+t≤K)
    (hb : 0<b) (hl : b<μ.real (S∪T)) (hc : SurfaceClear μ)
    (ha : ∃ f, Capped μ (mark (S∪T)) b f) :
    Pencil (level μ Λ S T U b F) s t := by
  have := h.domain.law.finite
  have hp := point_law h.domain.points h.domain.positive
  refine make_pencil ht hs
    (charged_growth hp h.domain.active h.domain.retained ha hf.global _ s t) ?_
  exact fun _ hk hv => h.family hf hw hk hv hb hl (hl.trans_le measureReal_le_one) hc

end Mast

end Directions
