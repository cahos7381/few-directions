module

public import Directions.Rotation.Kinetic27Jump

/-!
# Transfer of local first variation to a regular motion
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsProbabilityMeasure ρ] {Λ γ σ : Measure ℝ}
    [IsFiniteMeasure Λ] [IsFiniteMeasure σ] {s t x y a b R : ℝ}

def Setting.motion (h : Setting ρ Λ γ R) (ho : ObservationBound ρ σ) (hc : σ ≪ volume) :
    Motion where
  clock := lineCDF σ
  cont := cdf_continuous hc
  mono := lineCDF_mono σ
  gap s x t y := turn ρ s (rankLine ρ s x) t (rankLine ρ t y)
  symm _ _ _ _ := turn_symm _ _ _ _ _
  triangle _ _ _ _ _ _ := turn_triangle _ _ _ _ _ _ _
  upper s x t y hx hy := by
    have ht := turn_absolute ho s (rankLine ρ s x) t (rankLine ρ t y)
    rwa [h.rank s hx,h.rank t hy] at ht

theorem Setting.local_steps (h : Setting ρ Λ γ R) (ho : ObservationBound ρ σ)
    (hc : σ ≪ volume) (ha : 0 < a) (hb : a < b)
    (hx : x ∈ Icc (0:ℝ) 1) (hs : Short ρ σ a s (rankLine ρ s x))
    (hd : DensityAt σ s (lineDensity σ s)) (hl : 0 < lineDensity σ s) :
    LocalSteps (h.motion ho hc) a b s x := by
  intro k hk δ hδ
  have ht : Tendsto (fun h : ℝ => s+k*h) (𝓝[>] 0) (𝓝 s) := by
    simpa only [mul_zero,add_zero] using (((show Tendsto (fun x : ℝ => x)
      (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul k).const_add s)
  have hu := (((cdf_continuous hc).tendsto s).comp ht).sub_const (lineCDF σ s) |>.abs
  rw [sub_self,abs_zero] at hu
  have hp := (scaled_clock hd hl hk).eventually (eventually_gt_nhds hl)
  filter_upwards [hs k hk ((b-a)/2) (half_pos (sub_pos.mpr hb)),hp,
    hu.eventually (eventually_lt_nhds hδ),eventually_mem_nhdsWithin] with v hv hp' hu' hv'
  obtain ⟨c,h₁,h₂⟩ := hv
  rw [h.rank s hx] at h₁
  rw [lt_div_iff₀ (show 0 < v from hv'),zero_mul] at hp'
  refine jump_of_weak hx (level_mem _ _ c) ha hb hu' hp' h₁ ?_
  apply (turn_triangle ρ s _ (s+k*v) c _ _).trans
  rw [turn_symm ρ (s+k*v) c,h.rank_turn_zero,add_zero]
  exact h₂

theorem Setting.regular (h : Setting ρ Λ γ R) (ho : ObservationBound ρ σ)
    (hc : σ ≪ volume) (ha : 45961/69880 < a) (hb : a < b)
    (hl : ∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) :
    Regular (h.motion ho hc) a b := by
  intro f g hf hg A B hab hh
  have ha' : 0 < a := lt_trans (by norm_num) ha
  let p (s : ℝ) := rankLine ρ s (f s)
  have hp : Controlled σ a (fun s => level ρ s (p s)) := by
    rw [show (fun s => level ρ s (p s)) = f from funext fun s => h.rank s (hf.range s)]
    exact ⟨ha'.le,hf.speed⟩
  have hg' : Controlled σ 1 g := ⟨zero_le_one,hg⟩
  have hz : deriv g =ᵐ[volume.restrict (Ioo A B)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (hg'.deriv_ae hc),
      ae_restrict_of_ae (h.short_ae ha ho hc hl hp),ae_restrict_of_ae (lineDensity_ae σ)]
      with s hs hd ht he
    rcases lt_or_ge 0 (lineDensity σ s) with hpos|hpos
    · have hu := h.local_steps ho hc ha' hb (hf.range s) (ht hpos) he hpos
      have hc' : g =ᶠ[𝓝 s] (fun _ => g s) := hh s hs hu
      exact ((hasDerivAt_const s (g s)).congr_of_eventuallyEq hc').deriv
    exact abs_nonpos_iff.mp (by linarith only [hd,hpos])
  apply sub_eq_zero.mp
  rw [← hg'.integral_deriv hc hab.le,integral_Ioc_eq_integral_Ioo,integral_congr_ae hz,
    integral_zero]

end Directions.Kinetic
