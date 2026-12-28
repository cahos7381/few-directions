module

public import Directions.Reduction.BandGapAngularScale

/-!
# Extracting the direction ratio under the asymptotic three-halves hypothesis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

theorem ratio_upper (hp : 0 < P.card) {b : ℝ}
    (h : ((lines P).card:ℝ) ≤ b * P.card) : directionRatio P ≤ b := by
  rw [directionRatio, div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < P.card), ← card_lines]
  exact h

theorem extract_ratio (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) :
    ∃ (φ : ℕ → ℕ) (c : ℝ), StrictMono φ ∧ c ∈ Set.Icc (0:ℝ) (3/2) ∧
      (∀ i, (codes (Q (φ i))).Nonempty) ∧
      Tendsto (fun i => directionRatio (Q (φ i))) atTop (𝓝 c) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hs.eventually (eventually_gt_atTop 1)).and
    (hm (1/2) (by norm_num)))
  let ψ := fun i : ℕ => N+i
  have hψ : StrictMono ψ := fun i j h => Nat.add_lt_add_left h N
  have hh (i) := hN (ψ i) (Nat.le_add_right _ i)
  have hn (i) : 0 < (Q (ψ i)).card := lt_trans zero_lt_one (hh i).1
  have hI (i) : directionRatio (Q (ψ i)) ∈ Set.Icc (0:ℝ) 2 := by
    refine ⟨by unfold directionRatio; positivity, ratio_upper (hn i) ?_⟩
    linarith [(hh i).2]
  obtain ⟨c,hc,σ,hσ,hlim⟩ := isCompact_Icc.tendsto_subseq hI
  refine ⟨ψ ∘ σ,c,hψ.comp hσ,⟨hc.1,?_⟩, fun i => code_nonempty (hh (σ i)).1,hlim⟩
  by_contra! h
  let ε := (c - 3/2)/2
  have he : 0 < ε := by unfold ε; linarith
  have he' : 3/2 + ε < c := by unfold ε; linarith
  obtain ⟨i,hi,hj⟩ := ((hlim.eventually_const_lt he').and
    ((hψ.comp hσ).tendsto_atTop.eventually (hm ε he))).exists
  exact hi.not_ge (ratio_upper (hn (σ i)) hj)

end BandGap

end Directions
