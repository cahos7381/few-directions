module

public import Directions.Reduction.FrostProjection

/-!
# Passage from all projected Jacobians to a continuous potential
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

open Plex
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B D : ℝ}
  {ι : Type*} {L : Filter ι} [L.NeBot] {P A S : ι → Finset ℂ}
  {T : Set ℂ} {v z x : ℂ}

def U (μ : Measure ℂ) (v z : ℂ) := logValue μ (gap v z)

theorem Cloud.uniform_jac (h : Cloud L P A μ C α B) (ht : IsCompact T)
    (hn : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ v∈T, ∀ z∈P i,
      |Real.log ‖jac (A i) v z‖ / ((P i).card:ℝ) - U μ v z| < ε := by
  obtain ⟨D,hD,hd⟩ := compact_gain ht hn
  have ha := h.uniform_log (z:=fun y : ℂ × ℂ => y.2) (ht.prod (isCompact_closedBall (0:ℂ) B))
    gap_continuous hD (fun y hy => hd _ hy.1 _) (fun _ _ => gap_zero ..) he
  filter_upwards [ha,h.bound] with i hi hb
  intro v hv z hz
  rw [log_jac (hn _ hv)]
  exact hi (v,z) ⟨hv,by simpa using hb _ hz⟩ hz

omit [L.NeBot] in
theorem Cloud.continuous_integral (h : Cloud L P A μ C α B)
    {Y : Type*} [MetricSpace Y] [LocallyCompactSpace Y] {g : Y → ℂ → ℝ}
    (hf : Continuous (Function.uncurry g)) : Continuous (fun y => ∫ x, g y x ∂μ) := by
  have hh : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0:ℂ) B := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using h.compact
  have hg := continuous_parametric_integral_of_continuous (μ:=μ) hf
    (isCompact_closedBall (0:ℂ) B)
  simpa only [Measure.restrict_eq_self_of_ae_mem hh] using hg

theorem Cloud.continuous_potential (h : Cloud L P A μ C α B) (ht : IsCompact T)
    (hn : ∀ v∈T, v.im≠0) :
    ContinuousOn (Function.uncurry (U μ)) (T ×ˢ (Set.univ : Set ℂ)) := by
  obtain ⟨D,hD,hd⟩ := compact_gain ht hn
  rw [Metric.continuousOn_iff]
  intro y hy ε he
  have he' : 0<ε/4 := by positivity
  obtain ⟨r,hr,-,hb⟩ := small_radius h.exponent C D he'
  have hg := h.continuous_integral (log_kernel_continuous gap_continuous hr)
  obtain ⟨δ,hδ,hu⟩ := Metric.continuous_iff.mp hg y _ he'
  refine ⟨δ,hδ,?_⟩
  intro w hw hwy
  have h₁ := hu w hwy
  have h₂ := (h.integral_error hD (hd _ hy.1 y.2) (gap_left ..) hr).2
  have h₃ := (h.integral_error hD (hd _ hw.1 w.2) (gap_left ..) hr).2
  rw [Real.dist_eq,abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ h₃
  change -ε < logValue μ (gap w.1 w.2) - logValue μ (gap y.1 y.2) ∧ _
  change _ ∧ logValue μ (gap w.1 w.2) - logValue μ (gap y.1 y.2) < ε
  constructor <;> linarith

theorem Cloud.continuous_at_view (h : Cloud L P A μ C α B) (hv : v.im≠0) :
    Continuous (U μ v) := by
  have hc := h.continuous_potential (isCompact_singleton (x:=v))
    (fun _ hw => Set.mem_singleton_iff.mp hw ▸ hv)
  have ha : Continuous (fun z : ℂ => (v,z)) := continuous_const.prodMk continuous_id
  exact hc.comp_continuous ha (fun x => ⟨rfl,Set.mem_univ _⟩)

end Frost

end Directions
