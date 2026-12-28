module

public import Directions.Reduction.BandGapKernelObstruction

/-!
# A fixed positive slack follows by diagonal extraction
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

/-- An almost tight system at a prescribed relative error. -/
def Tight (P : Finset ℂ) (ε : ℝ) : Prop :=
  ∃ t q : ℝ, 0 ≤ t ∧ t ≤ ε ∧ 0 ≤ q ∧ q ≤ ε ∧
    ∃ V E M, System P V E M t (2*q) ε ∧ (∑ d ∈ V, M d) ≤ (2 + 28*ε) * P.card

def grain (n : ℕ) := ((↑(n+2) : ℝ))⁻¹

theorem grain_limit : Tendsto grain atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((n+2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id)
  exact ht.inv_tendsto_atTop

theorem grain_range (n : ℕ) : 0 < grain n ∧ grain n ≤ 1/2 :=
  inverse_bounds (show 2 ≤ n+2 by omega)

theorem uniform_slack (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ᶠ i in atTop, ¬ Tight (P i) (a:ℝ)⁻¹ := by
  by_contra h
  have hbad (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ Tight (P i) (grain k) := by
    have hf : ¬ ∀ᶠ i in atTop, ¬ Tight (P i) (grain k) :=
      fun he => h ⟨k+2, by omega, he⟩
    simpa only [not_not] using (frequently_atTop.mp (not_eventually.mp hf)) k
  choose φ hφ hg using hbad
  have hlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hl' : EmpiricalLimit (P ∘ φ) μ := fun f hf => (hl f hf).comp hlim
  unfold Tight at hg
  choose t q ht₁ ht₂ hq₁ hq₂ hsys using hg
  have hg₁ (i : ℕ) : 0 ≤ grain i := (grain_range i).1.le
  have hg₂ (i : ℕ) : grain i ≤ 1 := by linarith [(grain_range i).2]
  have hq' (i : ℕ) : q i ^ 2 ≤ 1 := by
    have hx := (hq₂ i).trans (hg₂ i)
    nlinarith [hq₁ i]
  have hc : Tendsto (fun i => 2 + 28 * grain i) atTop (𝓝 2) := by
    simpa using (grain_limit.const_mul 28).const_add 2
  exact no_budgets hl' (fun i => hp (φ i)) (fun i => hn (φ i))
    (fun i => hdiam (φ i)) hs ht ht₁ hq₁ hq' hg₁ hg₂
    (squeeze_zero ht₁ ht₂ grain_limit) (squeeze_zero hq₁ hq₂ grain_limit)
    grain_limit hc hsys

end BandGap

end Directions
