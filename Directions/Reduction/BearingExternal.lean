module

public import Directions.Reduction.BearingSigned

/-!
# Extending the real part of a local field without changing its sample values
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
open BandGap
variable {μ ν ρ Λ : Measure ℂ} {Q R H S' : ℕ → Finset ℂ} {t : ℕ → ℂ}
  {C α B T R₀ : ℝ} {σ ψ : ℂ → ℂ} {ω : ℕ → ℂ → ℂ}

/-- A retraction onto the disk used for the continuous logarithmic test only. -/
def retract (a : ℝ) (x : ℂ) := (max 1 (‖x‖/a) : ℝ)⁻¹ • x

theorem retract_continuous (a : ℝ) : Continuous (retract a) := by
  have hn (x : ℂ) : max 1 (‖x‖/a) ≠ 0 := (zero_lt_one.trans_le (le_max_left ..)).ne'
  unfold retract
  exact ((continuous_const.max (continuous_norm.div_const a)).inv₀ hn).smul continuous_id

theorem retract_bound {a : ℝ} (ha : 0<a) (x : ℂ) : ‖retract a x‖≤a := by
  have hp : 0<max 1 (‖x‖/a) := zero_lt_one.trans_le (le_max_left ..)
  rw [retract,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_le_iff₀ hp]
  exact (div_le_iff₀ ha).mp (le_max_right ..)

theorem retract_eq {a : ℝ} (ha : 0<a) (hx : ‖x‖≤a) : retract a x=x := by
  rw [retract,max_eq_left ((div_le_one ha).mpr hx),inv_one,one_smul]

theorem field_extension (hf : ContinuousOn ψ (Metric.ball 0 R₀))
    (hB : 0<B) (ht : 0≤T) (hs : B*T+B < R₀) :
    ∃ F : ℂ → ℝ, Continuous F ∧ ∀ t : ℂ, ‖t‖≤T → ∀ x : ℂ, ‖x‖≤B →
      F (project t x)=(ψ (project t x)).re := by
  have hp : 0<B*T+B := by positivity
  refine ⟨fun z => (ψ (retract (B*T+B) z)).re,?_,?_⟩
  · apply Complex.continuous_re.comp
    exact hf.comp_continuous (retract_continuous _) (fun x => by
      rw [Metric.mem_ball,dist_zero_right]
      exact (retract_bound hp x).trans_lt hs)
  · intro t hu x hx
    have he : ‖project t x‖ ≤ B*T+B := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul ((abs_re_le_norm x).trans hx) hu (norm_nonneg _) hB.le)
        ((abs_im_le_norm x).trans hx)
    simp only [retract_eq hp he]

theorem projected_tracks {F : ℂ → ℝ} (hf : Continuous F) (h : Cloud atTop Q R μ C α B)
    (ht : Tendsto t atTop (𝓝 v)) :
    Tracks atTop R (fun i x => F (project (t i) x)) (fun x => F (project v x)) := by
  have hc : Continuous (fun p : ℂ × ℂ => F (project p.1 p.2)) := by unfold project;fun_prop
  have hg := ((isCompact_closedBall v 1).prod
    (isCompact_closedBall (0:ℂ) B)).uniformContinuousOn_of_continuous hc.continuousOn
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hg _ he
  filter_upwards [h.bound,h.sub,ht.eventually (Metric.closedBall_mem_nhds v zero_lt_one),
    Metric.tendsto_nhds.mp ht δ hδ] with i hb hr hu hi
  intro x hx
  have hx' : x∈Metric.closedBall (0:ℂ) B := by simpa using hb x (hr hx)
  rw [←Real.dist_eq]
  exact hh (t i,x) ⟨hu,hx'⟩ (v,x) ⟨Metric.mem_closedBall_self zero_le_one,hx'⟩
    (by rw [Prod.dist_eq];exact max_lt hi (by simpa using hδ))

end Bearing

end Directions
