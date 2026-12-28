module

public import Directions.Rotation.Kinetic27Norming

/-!
# Slow motion or simultaneous crossings on both sides of a probe
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} {σ ν : Measure ℝ} {s t a m l q : ℝ} {b : ℝ → ℝ}

/-- The rank path already gives short steps in both directions. -/
def SlowAt (ρ : Measure Plane) (σ : Measure ℝ) (b : ℝ → ℝ) (s a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 s,
    turn ρ s (b s) t (b t) ≤ (a+ε) * |lineCDF σ t-lineCDF σ s|

/-- A fixed horizontal cut detects a uniform first order excess over
the net flow across the moving line. -/
def FastAt (ρ : Measure Plane) (b : ℝ → ℝ) (s q : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[≠] s,
    |level ρ t (b t) - level ρ s (b s)| + δ*|t-s| <
      |probe ρ t (b t) q - probe ρ s (b s) q|

theorem tendsto_abs_slope {f : ℝ → ℝ} (h : HasDerivAt f m s) :
    Tendsto (fun t => |f t-f s| / |t-s|) (𝓝[≠] s) (𝓝 |m|) := by
  simpa only [Function.comp_def,slope_def_field,abs_div] using
    (hasDerivAt_iff_tendsto_slope.mp h).abs

theorem slow_of_primitive
    (hν : ∀ s t : ℝ, s ≤ t → turn ρ s (b s) t (b t) ≤ lineCDF ν t-lineCDF ν s)
    (hs : DensityAt σ s l) (hp : 0 < l) (hd : DensityAt ν s m) (hm : |m| ≤ a*l) :
    SlowAt ρ σ b s a := by
  intro ε he
  have hg : |m| < (a+ε)*|l| := by
    rw [abs_of_pos hp]
    linarith only [hm,mul_pos he hp]
  have ht := (tendsto_abs_slope hd).eventually_lt
    ((tendsto_abs_slope hs).const_mul (a+ε)) hg
  filter_upwards [eventually_nhdsWithin_iff.mp ht] with t h
  rcases eq_or_ne t s with hts|hts
  · subst t
    simp [turn_self]
  have hu := h (mem_compl_singleton_iff.mpr hts)
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (abs_pos.mpr (sub_ne_zero.mpr hts))] at hu
  apply le_trans _ hu.le
  rcases le_total s t with h|h
  · exact (hν s t h).trans (le_abs_self _)
  rw [turn_symm,abs_sub_comm]
  exact (hν t s h).trans (le_abs_self _)

theorem fast_of_probe
    (h : HasDerivAt (fun t => level ρ t (b t)) l s)
    (hp : HasDerivAt (fun t => probe ρ t (b t) q) m s) (hl : |l| < |m|) :
    FastAt ρ b s q := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr hl)
  refine ⟨δ,hδ,?_⟩
  have hh := ((tendsto_abs_slope h).add_const δ).eventually_lt (tendsto_abs_slope hp)
    (by linarith only [hδ'])
  filter_upwards [hh,self_mem_nhdsWithin] with t ht hts
  have h₁ := abs_pos.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hts))
  rw [← div_lt_div_iff_of_pos_right h₁, add_div, mul_div_cancel_right₀ _ h₁.ne']
  exact ht

variable [IsFiniteMeasure ρ] [IsFiniteMeasure σ]

theorem dichotomy_shift (ho : ObservationBound ρ σ) (ha : σ ≪ volume)
    (hv : ∀ x : ℝ, ρ (Prod.fst ⁻¹' {x}) = 0)
    (hb : Controlled σ a (fun s => level ρ s (b s))) (r : ℝ) :
    ∀ᵐ s : ℝ, 0 < lineDensity σ s →
      SlowAt ρ σ b s a ∨ ∃ i : ℚ, FastAt ρ b s (i+r) := by
  have hc := control_samples ho hb r
  obtain ⟨ν,_,_,hn,hd⟩ := metric_primitive ha hc (norming_samples hv b r)
  filter_upwards [hd,hb.differentiable ha,lineDensity_ae σ,topSpeed_bounds ha hc,
    ae_all_iff.mpr fun i => (hc i).differentiable ha] with s hs ht hl htop hh
  intro hp
  rcases le_or_gt (topSpeed (samples ρ b r) s) (a*lineDensity σ s) with hm|hm
  · exact .inl (slow_of_primitive hn hl hp hs (by rwa [abs_of_nonneg htop.1]))
  right
  have hi : ∃ i : ℚ, a*lineDensity σ s < |deriv (samples ρ b r i) s| := by
    by_contra! hu
    exact hm.not_ge (ciSup_le hu)
  obtain ⟨i,hi⟩ := hi
  exact ⟨i,fast_of_probe ht (hh i) ((hb.deriv_bound hl ht).trans_lt hi)⟩

theorem dichotomy (ho : ObservationBound ρ σ) (ha : σ ≪ volume)
    (hv : ∀ x : ℝ, ρ (Prod.fst ⁻¹' {x}) = 0)
    (hb : Controlled σ a (fun s => level ρ s (b s))) :
    ∀ᵐ s : ℝ, 0 < lineDensity σ s →
      SlowAt ρ σ b s a ∨ ∀ d : ℝ, ∃ q : ℝ, q ≠ d ∧ FastAt ρ b s q := by
  have he : ∀ᵐ r : ℝ, r ∉ range (fun i : ℚ => (i:ℝ)) := by
    simp only [ae_iff,not_not]
    exact (countable_range _).measure_zero _
  obtain ⟨r,hr⟩ := he.exists
  filter_upwards [dichotomy_shift ho ha hv hb 0,dichotomy_shift ho ha hv hb r] with s h₁ h₂
  intro hp
  obtain h|⟨i,hi⟩ := h₁ hp
  · exact .inl h
  obtain h|⟨j,hj⟩ := h₂ hp
  · exact .inl h
  right
  intro d
  rw [add_zero] at hi
  rcases eq_or_ne (i:ℝ) d with hd|hd
  · refine ⟨j+r,?_,hj⟩
    intro hjd
    apply hr
    refine ⟨i-j,?_⟩
    simp only [Rat.cast_sub]
    linarith
  exact ⟨i,hd,hi⟩

end Directions.Kinetic
