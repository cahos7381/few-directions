module

public import Directions.Reduction.HarmonicViewHollow

/-!
# Projection minimum principle including bounded components of the complement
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

open Plex

theorem touch_point (hv : v.im≠0) (hr : 0<r) (hs : gap v x y = r) :
    ∃ w : ℂ, w ∈ closure (Metric.ball (0:ℂ) 1) ∧ shift v x r w = y := by
  refine ⟨(project v y-project v x)/(r:ℂ),?_,?_⟩
  · rw [closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right,norm_div,
      Complex.norm_real,Real.norm_of_nonneg hr.le,norm_sub_rev]
    rw [Frost.gap] at hs
    rw [hs,div_self hr.ne']
  · apply Plex.injective hv
    rw [shift,undo_view hv,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr.ne')]
    ring

variable [IsFiniteMeasure μ]

theorem touch_bottom (h : Cloud L Q A μ C α B) (hv : v.im≠0)
    (he : ∀ y, U μ v x ≤ U μ v y) (hr : 0<r)
    (hs : ∀ y∈live μ, r ≤ gap v x y) (hy : gap v x y = r) :
    U μ v y = U μ v x := by
  have ha : Set.EqOn ((U μ v) ∘ shift v x r) (fun _ => U μ v x) (Metric.ball (0:ℂ) 1) := by
    have hm : ∀ w : ℂ, ‖w‖<1 → 0≤(profile μ (hollow v x r) w).re := by
      intro w hw
      rw [← difference h hv hr hs hw]
      exact sub_nonneg.mpr (he _)
    intro w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    exact sub_eq_zero.mp ((difference h hv hr hs hw).trans
      ((hollow_bound hr hs).min_zero hm hw))
  obtain ⟨w,hw,rfl⟩ := touch_point hv hr hy
  exact ha.closure ((h.continuous_at_view hv).comp (shift_continuous v x r))
    continuous_const hw

theorem plane_min (h : Cloud L Q A μ C α B) (hv : v.im≠0)
    (hp : p ∈ live μ) (hm : IsMinOn (U μ v) (live μ) p) (q : ℂ) :
    U μ v p ≤ U μ v q := by
  obtain ⟨x,hx⟩ := exists_bottom h hv hp
  refine le_trans ?_ (hx q)
  by_cases hxs : x∈live μ
  · exact hm hxs
  obtain ⟨y,hy,hmin⟩ := (live_disk h).exists_isMinOn ⟨p,hp⟩ (gap_left v x).continuousOn
  have hr := gap_pos hv (show x≠y from fun hxy => hxs (hxy.symm ▸ hy))
  rw [← touch_bottom h hv hx hr (fun _ hz => hmin hz) (y:=y) rfl]
  exact hm hy

end HarmonicView

end Directions
