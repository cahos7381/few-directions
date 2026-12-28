module

public import Directions.Margin.Tint28Mean
public import Directions.Margin.Tint28Weak

/-!
# Continuity of unit-colour correlations including coincident points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}
open MeasureTheory Filter
open scoped Topology ENNReal
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {Q : ℕ → Finset ℂ}


theorem phase_norm (hu : ∀ w, ‖Z w‖ = 1) (p : ℂ × ℂ) : |corr Z p| ≤ 1 := by
  exact (abs_re_le_norm _).trans (by simp [hu])

theorem coincident (hu : ∀ w, ‖Z w‖ = 1) (x : ℂ) :
    corr Z (x,x) = 1 := by
  simp [corr,mul_conj,normSq_eq_norm_sq,hu]

theorem cost_near (hu : ∀ w, ‖Z w‖ = 1) (p : ℂ × ℂ) :
    |corr Z p - 1| ≤ dist (Z (p.1,code (p.1-p.2))) (Z (p.2,code (p.1-p.2))) := by
  let a := Z (p.1,code (p.1-p.2))
  let b := Z (p.2,code (p.1-p.2))
  have hb : ‖b‖ = 1 := hu _
  have he : corr Z p - 1 = ((a-b) * conj b).re := by
    rw [sub_mul,mul_conj,normSq_eq_norm_sq,hb]
    simp [a,b,corr]
  rw [he,dist_eq_norm]
  exact (abs_re_le_norm _).trans (by rw [norm_mul,norm_conj,hb,mul_one])

theorem code_bound (z : ℂ) : ‖code z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,code]
  exact (code_norm hz).le

theorem corr_cont (hu : ∀ w, ‖Z w‖ = 1) (hc : Continuous Z) : Continuous (corr Z) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  by_cases h : x = y
  · subst y
    apply Metric.continuousAt_iff.mpr
    intro ε he
    have ht := ((isCompact_closedBall x 1).prod (isCompact_closedBall (0:ℂ) 1)).uniformContinuousOn_of_continuous
      hc.continuousOn
    obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp ht ε he
    refine ⟨min 1 (δ/2),lt_min zero_lt_one (by positivity),?_⟩
    rintro ⟨p,q⟩ hpq
    rw [Prod.dist_eq] at hpq
    have ⟨hp,hq⟩ := max_lt_iff.mp hpq
    have hw : code (p-q) ∈ Metric.closedBall (0:ℂ) 1 := by
      simpa using code_bound (p-q)
    rw [Real.dist_eq,coincident hu]
    refine (cost_near hu (p,q)).trans_lt (hh (p,code (p-q)) ⟨Metric.mem_closedBall.mpr
      (hp.le.trans (min_le_left ..)),hw⟩ (q,code (p-q)) ⟨Metric.mem_closedBall.mpr
      (hq.le.trans (min_le_left ..)),hw⟩ ?_)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    have hs := dist_triangle p x q
    rw [dist_comm x q] at hs
    exact hs.trans_lt (by linarith [hp.trans_le (min_le_right ..),hq.trans_le (min_le_right ..)])
  have hs : ContinuousAt (fun p : ℂ × ℂ => code (p.1-p.2)) (x,y) :=
    (code_cont (sub_ne_zero.mpr h)).comp (x:=(x,y)) (f:=fun p : ℂ × ℂ => p.1-p.2)
      (continuous_fst.sub continuous_snd).continuousAt
  unfold corr
  fun_prop

end BandGap.Tint

end Directions
