module

public import Directions.Reduction.HarmonicViewEquilibrium

/-!
# The projected logarithmic potential attains a global minimum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}
open Frost BandGap Fekete
variable {ι : Type*} {L : Filter ι} [L.NeBot] {Q A : ι → Finset ℂ}
  {C α B : ℝ} {Λ : Measure ℂ} {p q : ℂ}

variable [IsFiniteMeasure μ]

theorem exterior (h : Cloud L Q A μ C α B) (hv : v.im≠0) (hp : p ∈ live μ) :
    ∃ R : ℝ, ‖p‖≤R ∧ ∀ x : ℂ, R < ‖x‖ → U μ v p ≤ U μ v x := by
  obtain ⟨y,hy,hmax⟩ := (live_disk h).exists_isMaxOn ⟨p,hp⟩ (gap_left v p).continuousOn
  have hpg := positive_gain v
  refine ⟨B + Frost.gain v * gap v p y,?_,fun x hx => ?_⟩
  · have hb : ‖p‖≤B := live_subset continuous_norm h.compact hp
    exact hb.trans (le_add_of_nonneg_right (mul_nonneg hpg.le (norm_nonneg _)))
  apply integral_mono_ae (view_log h hv p) (view_log h hv x)
  filter_upwards [live_ae μ, h.compact, avoids_eye h p] with z hz hb hne
  change Real.log (gap v p z) ≤ Real.log (gap v x z)
  apply Real.log_le_log (gap_pos hv (Ne.symm hne))
  refine (show gap v p z ≤ gap v p y from hmax hz).trans ?_
  apply le_of_mul_le_mul_left _ hpg
  have ht := gain_bound hv x z
  rw [norm_sub_rev] at ht
  linarith [norm_sub_norm_le x z]

theorem exists_bottom (h : Cloud L Q A μ C α B) (hv : v.im≠0) (hp : p ∈ live μ) :
    ∃ x : ℂ, ∀ y, U μ v x ≤ U μ v y := by
  obtain ⟨R,hpR,he⟩ := exterior h hv hp
  have hball : p∈Metric.closedBall (0:ℂ) R := by simpa using hpR
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMinOn
    ⟨p,hball⟩ (h.continuous_at_view hv).continuousOn
  refine ⟨x,fun y => ?_⟩
  rcases le_or_gt ‖y‖ R with hy|hy
  · exact hx (by simpa using hy)
  · exact le_trans (hx hball) (he y hy)

end HarmonicView

end Directions
