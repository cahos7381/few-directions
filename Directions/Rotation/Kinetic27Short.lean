module

public import Directions.Rotation.Kinetic27Wedge

/-!
# Uniform short steps along arbitrary curves of controlled rank
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} {γ Λ σ η : Measure ℝ} {s b c k a l R : ℝ}

theorem scaled_clock (hd : DensityAt σ s l) (hl : 0 < l) (hk : |k| = 1) :
    Tendsto (fun h => |lineCDF σ (s+k*h) - lineCDF σ s| / h) (𝓝[>] 0) (𝓝 l) := by
  have ht : Tendsto (fun h : ℝ => s+k*h) (𝓝[>] 0) (𝓝[≠] s) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [mul_zero,add_zero] using (((show Tendsto (fun x : ℝ => x)
        (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul k).const_add s)
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    have hk' : k ≠ 0 := by intro h; simp [h] at hk
    exact ne_of_apply_ne (fun x : ℝ => x-s) (by
      rw [add_sub_cancel_left,sub_self]; exact mul_ne_zero hk' (ne_of_gt hh))
  have hu := (tendsto_abs_slope hd).comp ht
  rw [abs_of_pos hl] at hu
  apply hu.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply,add_sub_cancel_left,abs_mul,hk,one_mul,abs_of_pos (show 0 < h from hh)]

theorem strict_tangent [IsFiniteMeasure ρ] [IsFiniteMeasure η]
    (hd : DensityAt σ s l) (hl : 0 < l) (hk : |k| = 1)
    (hs : OrdinarySlice ρ s b η) (hp : HorizontalBound ρ R) (hv : value η c < a*l) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      turn ρ s b (s+k*h) (b-c*(k*h)) < a*|lineCDF σ (s+k*h)-lineCDF σ s| := by
  have hg := (turn_tangent hs hp hk c).eventually_lt ((scaled_clock hd hl hk).const_mul a) hv
  filter_upwards [hg,eventually_mem_nhdsWithin] with h hu hh
  rwa [← mul_div_assoc,div_lt_div_iff_of_pos_right (show 0 < h from hh)] at hu

def Short (ρ : Measure Plane) (σ : Measure ℝ) (a s b : ℝ) : Prop :=
  ∀ k : ℝ, |k| = 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ c : ℝ, |level ρ (s+k*h) c - level ρ s b| ≤ a*|lineCDF σ (s+k*h)-lineCDF σ s| ∧
      turn ρ s b (s+k*h) c ≤ (a+ε)*|lineCDF σ (s+k*h)-lineCDF σ s|

theorem short_slow {p : ℝ → ℝ} (hs : SlowAt ρ σ p s a)
    (hp : Controlled σ a (fun s => level ρ s (p s))) : Short ρ σ a s (p s) := by
  intro k _ ε he
  have ht : Tendsto (fun h : ℝ => s+k*h) (𝓝[>] 0) (𝓝 s) := by
    simpa only [mul_zero,add_zero] using (((show Tendsto (fun x : ℝ => x)
      (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul k).const_add s)
  filter_upwards [ht.eventually (hs ε he)] with h hh
  exact ⟨p (s+k*h),hp.abs _ _,hh⟩

theorem short_velocity [IsFiniteMeasure ρ] [IsFiniteMeasure η]
    (hd : DensityAt σ s l) (hl : 0 < l) (ha : 45961/69880 < a)
    (hs : OrdinarySlice ρ s b η) (hp : HorizontalBound ρ R)
    (hv : (69880/45961) * value η c ≤ l) : Short ρ σ a s b := by
  intro k hk ε he
  have h₁ : value η c < a*l := by linarith only [hv,mul_lt_mul_of_pos_right ha hl]
  filter_upwards [strict_tangent hd hl hk hs hp h₁] with h hh
  refine ⟨b-c*(k*h),?_,hh.le.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩
  exact (level_diff _ _ _ _ _).trans ((turn_symm _ _ _ _ _).le.trans hh.le)

theorem Setting.short_ae [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsFiniteMeasure σ]
    (h : Setting ρ Λ γ R) (ha : 45961/69880 < a)
    (ho : ObservationBound ρ σ) (hc : σ ≪ volume)
    (hl : ∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) {p : ℝ → ℝ}
    (hp : Controlled σ a (fun s => level ρ s (p s))) :
    ∀ᵐ s : ℝ, 0 < lineDensity σ s → Short ρ σ a s (p s) := by
  filter_upwards [hl,Volterra.good_slope_ae Λ,lineDensity_ae σ,dichotomy ho hc h.axes hp,
    ae_derivative_at_bounded_slope p,row_derivatives_ae ho hp hc] with s he hg hd hu hb hr
  intro hpos
  rcases hu hpos with hslow|hfast
  · exact short_slow hslow hp
  obtain ⟨q,hq,hf⟩ := hfast (-deriv p s)
  obtain ⟨η,hi,hs,c,hv⟩ := h.moving_velocity hg (hb (hf.local h.horiz h.nonneg)) hr ⟨q,hq,hf⟩
  rw [← he] at hv
  exact short_velocity hd hpos ha hs h.horiz hv

end Directions.Kinetic
