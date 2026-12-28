module

public import Directions.Margin.Sift28Converge

/-!
# Diagonal selection of a macroscopic exceptional set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

variable {μ : Measure ℂ} {P : ℕ → Finset ℂ}

/-- Successively finer scales. The finite threshold is allowed to depend on the precision. -/
def tolerance (i : ℕ) : ℝ := 68 * grain (i+2)

theorem tolerance_positive (i : ℕ) : 0 < tolerance i :=
  mul_pos (by norm_num) (grain_range _).1

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ => i+2) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i 2) tendsto_id
  unfold tolerance
  simpa only [mul_zero, Function.comp_apply] using (grain_limit.comp ht).const_mul (68:ℝ)

def Abundant (S : Finset ℂ) (δ : ℝ) : Prop :=
  ∃ A ⊆ S, 0.01205 * S.card ≤ (A.card : ℝ) ∧ Grouped S A δ

theorem marked_of_abundant (h : Ambient P μ)
    (ha : ∀ k, ∃ᶠ i in atTop, Abundant (P i) (tolerance k)) :
    ∃ (Q A : ℕ → Finset ℂ), Marked Q A μ tolerance := by
  have he (k : ℕ) : ∃ i, k ≤ i ∧ ∃ A ⊆ P i, 0.01205 * (P i).card ≤ (A.card : ℝ) ∧
      Grouped (P i) A (tolerance k) := frequently_atTop.mp (ha k) k
  choose φ hφ A hs hm hg using he
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have h' := ambient_comp h ht
  refine ⟨P ∘ φ,A,h'.size,?_,hs,hm,h'.regular,h'.isotropic,h'.bounded,h'.ratio,h'.nochief,
    tolerance_positive,tolerance_zero,hg,h'.probability,h'.limit,h'.diffuse,h'.graph,h'.line⟩
  intro i
  have hpos := card_pos.mpr (h.nonempty (φ i))
  have hi : (0:ℝ) < (A i).card := lt_of_lt_of_le (by positivity) (hm i)
  exact_mod_cast hi

theorem retained_of_rare (h : Ambient P μ) {k : ℕ}
    (ha : ¬ (∃ᶠ i in atTop, Abundant (P i) (tolerance k))) :
    ∃ (Q : ℕ → Finset ℂ) (ν : Measure ℂ) (C α : ℝ), Retained Q ν C α := by
  have hs : ∀ᶠ i in atTop, ∀ A ⊆ P i, Grouped (P i) A (tolerance k) →
      (A.card : ℝ) ≤ 0.01205 * (P i).card := by
    filter_upwards [not_frequently.mp ha] with i hi
    intro A hA hg
    exact le_of_not_ge fun he => hi ⟨A,hA,he,hg⟩
  obtain ⟨C,α,hC,hα,hq⟩ := eventual_residual h (by omega : 4 ≤ k + 2 + 2) le_rfl hs
  obtain ⟨Q,ν,hr⟩ := retained_of_tail h hC hα hq
  exact ⟨Q,ν,C,α,hr⟩

end Directions.BandGap.Sift
