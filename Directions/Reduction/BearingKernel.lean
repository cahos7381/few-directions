module

public import Directions.Reduction.BearingForm

/-!
# Compact lower bounds and continuous tests for direction logarithms
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}

theorem form_pos (hv : v.im≠0) (hd : d∈Metric.sphere (0:ℂ) 1) :
    0 < ‖form v d‖ :=
  norm_pos_iff.mpr (form_ne hv (by simpa using hd))

theorem kernel_joint {T : Set ℂ} (ht : ∀ t∈T, t.im≠0) :
    ContinuousOn (fun p : ℂ × ℂ => kernel p.1 p.2) (T ×ˢ Metric.sphere (0:ℂ) 1) := by
  exact form_joint.norm.continuousOn.log (fun p hp => (form_pos (ht _ hp.1) hp.2).ne')

theorem kernel_test (hv : v.im≠0) :
    ∃ f : ℂ → ℝ, Continuous f ∧ ∀ d, ‖d‖=1 → f d = kernel v d := by
  let K := Metric.sphere (0:ℂ) 1
  have hp : K.Nonempty := ⟨1,by simp [K]⟩
  have hc : Continuous (fun d => ‖form v d‖) := by unfold form;fun_prop
  obtain ⟨d,hd,hh⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn hp hc.continuousOn
  have hq := form_pos hv hd
  refine ⟨fun x => Real.log (max ‖form v d‖ ‖form v x‖),?_,?_⟩
  · exact (continuous_const.max hc).log (fun _ => (hq.trans_le (le_max_left ..)).ne')
  · intro t ht
    exact congrArg Real.log (max_eq_right (hh (by simpa [K] using ht : t∈K)))

theorem kernel_moves {ι : Type*} {u : ι → ℂ} {L : Filter ι}
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ d, ‖d‖=1 → |kernel (u i) d - kernel v d| < ε := by
  obtain ⟨T,ht,hv',hn,hu'⟩ := local_parameter hu hv
  have hc := (ht.prod (isCompact_sphere (0:ℂ) 1)).uniformContinuousOn_of_continuous
    (kernel_joint hn)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hc _ he
  filter_upwards [hu', Metric.tendsto_nhds.mp hu _ hδ] with i hi hk
  intro d hd
  have hd' : d∈Metric.sphere (0:ℂ) 1 := by simpa using hd
  rw [← Real.dist_eq]
  exact h (u i,d) ⟨hi,hd'⟩ (v,d) ⟨hv',hd'⟩
    (by rw [Prod.dist_eq];exact max_lt hk (by simpa using hδ))

theorem log_factor (hv : v.im≠0) (P : Finset ℂ) :
    Real.log ‖factor P v‖ / P.card = Frost.average P.card (codes P) (kernel v) := by
  rw [factor,norm_prod,Real.log_prod (fun _ hd =>
    norm_ne_zero_iff.mpr (form_ne hv (norm_direction hd)))]
  rfl

end Bearing

end Directions
