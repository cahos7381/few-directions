module

public import Directions.Rotation.Kinetic27Relative

/-!
# Transverse limits on a horizontal window disjoint from the pivot
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {s h d a c u v C w D : ℝ} {b : ℝ → ℝ}
    {X : Set ℝ} {f g : ℝ → ℝ}

theorem relative_squeeze (hf : ∀ h, 0 ≤ f h) (hg : Tendsto g (𝓝[≠] 0) (𝓝 c))
    (he : ∀ᶠ h in 𝓝[≠] (0:ℝ), u * f (u*h) ≤ g h ∧ g h ≤ v * f (v*h))
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : (0 < u ∧ v ≤ C*u) ∨ (v < 0 ∧ C*v ≤ u)) :
    Relative f C := by
  intro ε hε
  have h₀ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x in 𝓝[≠] (0:ℝ),
      u * f x ≤ c + δ ∧ c - δ ≤ v * f x := by
    have h₁ := he.and ((hg.eventually (eventually_lt_nhds (lt_add_of_pos_right c hδ))).and
      (hg.eventually (eventually_gt_nhds (sub_lt_self c hδ))))
    filter_upwards [(divided_puncture hu).eventually h₁,(divided_puncture hv).eventually h₁]
      with x hx hy
    have h₂ := hx.1.1.trans hx.2.1.le
    have h₃ := hy.2.2.le.trans hy.1.2
    rw [mul_div_cancel₀ x hu] at h₂
    rw [mul_div_cancel₀ x hv] at h₃
    exact ⟨h₂,h₃⟩
  unfold Compares
  rcases hr with ⟨ha,hb⟩|⟨ha,hb⟩
  · have ht := h₀ (u*ε/2) (by positivity)
    filter_upwards [ht.prod_mk ht] with p h
    apply le_of_mul_le_mul_left _ ha
    linarith only [h.1.1,h.2.2,mul_le_mul_of_nonneg_right hb (hf p.2)]
  have ht := h₀ (-v*ε/2) (by have := neg_pos.mpr ha; positivity)
  filter_upwards [ht.prod_mk ht] with p h
  apply le_of_mul_le_mul_left _ (neg_pos.mpr ha)
  linarith only [h.2.1,h.1.2,mul_le_mul_of_nonneg_right hb (hf p.2)]

theorem cell_squeeze (hd : HasDerivAt b d s) (hx : MeasurableSet X)
    (hw : 0 < w) (hu : ∀ x ∈ X, u + w ≤ x + d) (hv : ∀ x ∈ X, x + d ≤ v-w) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), u * vertical ρ s (b s) X (u*h) ≤ diagonal ρ s b X h ∧
      diagonal ρ s b X h ≤ v * vertical ρ s (b s) X (v*h) := by
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
  simp only [smul_eq_mul,inv_mul_eq_div] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht _ hw,eventually_mem_nhdsWithin] with h hh h₀
  rw [Real.dist_eq,abs_lt] at hh
  refine diagonal_bounds hx h₀ (fun x h => ?_) (fun x h => ?_)
  · linarith only [hu x h,hh.1]
  linarith only [hv x h,hh.2]

theorem cell_relative (hd : HasDerivAt b d s) (hx : MeasurableSet X)
    (ha : HasDerivAt (fun t => weight ρ t (b t) X) c s)
    (hc : 1 < C) (hw : 0 < w) (hR : 2*w*(C+1) ≤ (C-1)*D)
    (hr : ∀ x ∈ X, D ≤ |x+d|) (ht : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ w) :
    Relative (vertical ρ s (b s) X) C := by
  rcases X.eq_empty_or_nonempty with he|⟨p,hp⟩
  · subst X
    intro ε hε
    exact Eventually.of_forall (fun p => by simp [vertical,hε.le])
  let u := p+d-2*w
  let v := p+d+2*w
  have hu (x : ℝ) (hx : x ∈ X) : u + w ≤ x + d := by
    dsimp [u]; linarith only [(abs_le.mp (ht p hp x hx)).2]
  have hv (x : ℝ) (hx : x ∈ X) : x + d ≤ v - w := by
    dsimp [v]; linarith only [(abs_le.mp (ht p hp x hx)).1]
  have ht' : 2*w < D := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hc).le
    linarith only [hR,hw]
  have hcf := sub_pos.mpr hc
  have hbound := cell_squeeze (ρ := ρ) hd hx hw hu hv
  rcases le_or_gt 0 (p+d) with hg|hg
  · have h' := hr p hp
    rw [abs_of_nonneg hg] at h'
    have hu' : 0 < u := by dsimp [u]; linarith
    have hv' : 0 < v := by dsimp [v]; linarith
    apply relative_squeeze (vertical_pos _ _ _ _) (diagonal_tendsto ha) hbound
      hu'.ne' hv'.ne'
    refine .inl ⟨hu',?_⟩
    dsimp [u,v]
    linarith only [hR,mul_le_mul_of_nonneg_left h' hcf.le]
  have h' := hr p hp
  rw [abs_of_neg hg] at h'
  have hu' : u < 0 := by dsimp [u]; linarith
  have hv' : v < 0 := by dsimp [v]; linarith
  apply relative_squeeze (vertical_pos _ _ _ _) (diagonal_tendsto ha) hbound
    hu'.ne hv'.ne
  refine .inr ⟨hv',?_⟩
  dsimp [u,v]
  linarith only [hR,mul_le_mul_of_nonneg_left h' hcf.le]

end Directions.Kinetic
