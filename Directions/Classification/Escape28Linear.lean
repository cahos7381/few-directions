module

public import Directions.Classification.Escape28Windows
public import Directions.Classification.Escape28Compact

/-!
# A common linear bound at every point of the limiting plane

The key observation is that each support point has a partner with a uniformly
good slope. Two pencils on the same line then control a whole projection strip.
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter Metric
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.BandGap.Escape28

variable {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ]
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {p q : ℂ} {v r δ : ℝ}

def strip (v : ℝ) (p : ℂ) (r : ℝ) := {z | |lineHeight v z - lineHeight v p| ≤ r}

theorem cover_strip (hδ : 0 < δ) (hr : 0 < r)
    (hd : 2*δ ≤ |q.re-p.re|) (hv : v = slope p q) :
    strip v p r ⊆ slope p ⁻¹' closedBall v (r/δ) ∪ slope q ⁻¹' closedBall v (r/δ) := by
  have hne : q.re ≠ p.re := sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by positivity) hd))
  have he : lineHeight v q = lineHeight v p := by
    have h := height_slope hne v
    rw [← hv,sub_self,abs_zero,zero_mul] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  intro z hz
  change |lineHeight v z - lineHeight v p| ≤ r at hz
  have hh : r / δ * δ = r := div_mul_cancel₀ _ hδ.ne'
  rcases le_or_gt δ |z.re-p.re| with h|h
  · apply Or.inl
    exact slope_window_of_height (hδ.trans_le h)
      (hz.trans (hh.ge.trans (mul_le_mul_of_nonneg_left h (by positivity))))
  have hq : δ ≤ |z.re-q.re| := by
    have ht := abs_sub_le q.re z.re p.re
    rw [abs_sub_comm q.re z.re] at ht
    linarith
  apply Or.inr
  refine slope_window_of_height (hδ.trans_le hq) ?_
  rw [he]
  exact hz.trans (hh.ge.trans (mul_le_mul_of_nonneg_left hq (by positivity)))

theorem uniform_strips (hd : XDiffuse μ)
    (hv : ∀ p ∈ live μ, μ.map (slope p) ≤ γ) (ha : γ ≪ volume) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ live μ, ∃ v : ℝ, |v| ≤ K ∧
      ∀ r : ℝ, 0 < r → μ.real (strip v p r) ≤ K*r := by
  obtain ⟨δ,n,hδ,hh⟩ := distant_regular_angle hd hv ha
  let K : ℝ := 1+n+2*n/δ
  refine ⟨K,by unfold K; positivity,fun p hp => ?_⟩
  obtain ⟨q,hq,hx,hs⟩ := hh p hp
  have hK : 2*n/δ ≤ K := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨slope p q,hs.1.trans ?_,fun r hr => ?_⟩
  · unfold K
    linarith [show (0:ℝ) ≤ 2*n/δ by positivity]
  refine ((measureReal_mono (μ:=μ) (cover_strip hδ hr hx rfl)).trans
    (measureReal_union_le _ _)).trans ?_
  have h₁ := (slope_window_bound (hv p hp) _ _).trans
    (regularAngles_estimate hs (div_pos hr hδ))
  have h₂ := (slope_window_bound (hv q hq) _ _).trans
    (regularAngles_estimate hs (div_pos hr hδ))
  have he : (n:ℝ) * (r/δ) + n * (r/δ) = (2*n/δ)*r := by ring
  exact (add_le_add h₁ h₂).trans (he.le.trans (mul_le_mul_of_nonneg_right hK hr.le))

theorem ball_strip {K : ℝ} (hr : 0 < r) (hv : |v| ≤ K) :
    closedBall p r ⊆ strip v p ((1+K)*r) := by
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have h₁ : |z.re-p.re| ≤ r := (Complex.abs_re_le_norm (z-p)).trans hz
  have h₂ : |z.im-p.im| ≤ r := (Complex.abs_im_le_norm (z-p)).trans hz
  have he : lineHeight v z - lineHeight v p = (z.im-p.im) - v*(z.re-p.re) := by
    unfold lineHeight
    ring
  change |lineHeight v z - lineHeight v p| ≤ _
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg v),mul_le_mul_of_nonneg_right hv hr.le]

/-- Uniform linear growth on *all* disks, including centers off the support.
This is a claim about the limiting measure, not at the mesh of the samples. -/
def LinearGrowth (μ : Measure ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ.real (closedBall z r) ≤ C*r

theorem linear_growth (hd : XDiffuse μ)
    (hv : ∀ p ∈ live μ, μ.map (slope p) ≤ γ) (ha : γ ≪ volume) : LinearGrowth μ := by
  obtain ⟨K,hK,hh⟩ := uniform_strips hd hv ha
  refine ⟨K * (1+K) * 2, by positivity, fun z r hr => ?_⟩
  by_cases hz : μ (closedBall z r) = 0
  · rw [Measure.real,hz,ENNReal.toReal_zero]
    positivity
  obtain ⟨p,hp,hp'⟩ := pick_of_ae (pos_iff_ne_zero.mpr hz) (live_ae μ)
  obtain ⟨v,hv',hw⟩ := hh p hp'
  have hs : closedBall z r ⊆ closedBall p (2*r) := by
    intro y hy
    have hpy := dist_triangle y z p
    rw [dist_comm z p] at hpy
    exact Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp hp])
  refine ((measureReal_mono (μ:=μ) hs).trans (measureReal_mono (ball_strip (by positivity) hv'))).trans ?_
  exact (hw _ (by positivity)).trans_eq (by ring)

theorem Limit.linear {P : ℕ → Finset ℂ} {Λ : Measure ℂ} {B c : ℝ} (h : Limit P μ Λ B c) :
    LinearGrowth μ := by
  obtain ⟨κ,hκ⟩ := h.fibres
  have := hκ.finite
  have := h.finite
  have := h.diffuse
  have := OpenAngle28.diffuse_chart h.unit h.line
  exact linear_growth (x_diffuse_of_ray_null h.line) hκ.support hκ.absolute.slope

end Directions.BandGap.Escape28
