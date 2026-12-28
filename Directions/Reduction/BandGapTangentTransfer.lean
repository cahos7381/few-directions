module

public import Directions.Reduction.BandGapTangentProduct

/-!
# Transfer of finite prediction bounds to a test of a product measure
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem tube_total (P : Finset ℂ) (K : Set (ℂ × ℂ)) (δ : ℝ) :
    empiricalReal P (tubeRow P K δ) = (∑ e ∈ P ×ˢ P, tube K δ e) / (P.card:ℝ)^2 := by
  simp only [empiricalReal, tubeRow, sum_product, ← sum_div, pow_two]
  ring

theorem sparse_transfer {P : Finset ℂ} {J Q : ℕ}
    (hp : P.Nonempty) (hk : K.Nonempty) (hd : 0 < δ) (hn : Q*J ≤ P.card)
    (hh : Q * (closePairs P K δ).card ≤ Q * (P.card * J) + 8 * P.card^2) :
    (Q:ℝ) * empiricalReal P (tubeRow P K δ) ≤ 9 * δ := by
  have hn' : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  have hu : Q * (closePairs P K δ).card ≤ 9 * P.card^2 := by
    have hw := Nat.mul_le_mul_left P.card hn
    rw [show P.card * (Q * J) = Q * (P.card * J) by ring, ← sq] at hw
    omega
  have hu' : (Q:ℝ) * (closePairs P K δ).card ≤ 9 * (P.card : ℝ)^2 := by exact_mod_cast hu
  rw [tube_total, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (P.card:ℝ)^2)]
  calc
    _ ≤ (Q:ℝ) * ((closePairs P K δ).card * δ) :=
      mul_le_mul_of_nonneg_left (tube_upper hk hd P) (by positivity)
    _ = (Q:ℝ) * (closePairs P K δ).card * δ := by ring
    _ ≤ 9 * (P.card:ℝ)^2 * δ := mul_le_mul_of_nonneg_right hu' hd.le
    _ = _ := by ring

end BandGap

end Directions
