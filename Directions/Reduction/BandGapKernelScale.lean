module

public import Directions.Reduction.BandGapKernelCoarse

/-!
# A common coarse scale and compatible angular scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable {P : ℕ → Finset ℂ} {S : Set ℂ} {B : ℝ}

theorem coarse_scale (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ε ∧ ∀ᶠ i in atTop, Coarse (P i) R ε := by
  by_contra h
  let R := fun k => min ε (grain k)
  have hbad (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ ¬ Coarse (P i) (R k) ε := by
    have hf : ¬ ∀ᶠ i in atTop, Coarse (P i) (R k) ε :=
      fun hx => h ⟨R k, lt_min he (grain_range k).1, min_le_left _ _, hx⟩
    exact (frequently_atTop.mp (not_eventually.mp hf)) k
  choose φ hφ hg using hbad
  have hlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  unfold Coarse at hg
  push Not at hg
  choose x hx hfail using hg
  have hx' (k : ℕ) : x k ∈ Metric.closedBall (0:ℂ) B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_of_diameter (hn (φ k)) (hdiam (φ k)) _ (hx k)
  obtain ⟨p, _, ψ, hψ, hxlim⟩ := (isCompact_closedBall (0:ℂ) B).tendsto_subseq hx'
  have hr : Tendsto R atTop (𝓝 0) := squeeze_zero
    (fun k => (lt_min he (grain_range k).1).le) (fun _ => min_le_right _ _) grain_limit
  have hl' : EmpiricalLimit (fun i => P (φ (ψ i))) μ :=
    fun f hc => ((hl f hc).comp hlim).comp hψ.tendsto_atTop
  exact no_coarse_failure hl' (fun i => hp (φ (ψ i))) hxlim (hr.comp hψ.tendsto_atTop) he
    (fun i => hfail (ψ i))

theorem choose_step (B : ℝ) {a : ℕ} (ha : 2 ≤ a) {R : ℝ} (hR : 0 < R) :
    ∃ q : ℝ, 0 < q ∧ q ≤ (a:ℝ)⁻¹ ∧ 2 * a * q ≤ 1 ∧ 4 * a * a * (q * B) ≤ R := by
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  let d := 4 * (a:ℝ) * a * (|B|+1)
  have hd : 0 < d := by unfold d; positivity
  let q := min (1 / (2*(a:ℝ))) (R / d)
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have hq' : 2 * a * q ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < 2*a)]
    exact min_le_left _ _
  refine ⟨q, hq, ?_, hq', ?_⟩
  · apply le_of_mul_le_mul_left _ ha'
    rw [mul_inv_cancel₀ ha'.ne']
    linarith
  · have hs := (le_div_iff₀ hd).mp (show q ≤ R / d from min_le_right _ _)
    refine le_trans ?_ hs
    unfold d
    have hB : B ≤ |B| + 1 := by linarith [le_abs_self B]
    calc
      _ ≤ 4 * a * a * (q * (|B| + 1)) := by gcongr
      _ = _ := by ring

end BandGap

end Directions
