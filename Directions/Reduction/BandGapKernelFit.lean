module

public import Directions.Reduction.BandGapKernelBudget

/-!
# Finite concentration forces an approximate linear convolution
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε B : ℝ} {U : ℂ → ℂ} {w : ℂ → ℝ}

/-- The normalized sum over a finite sample. -/
def empirical (P : Finset ℂ) (f : ℂ → ℂ) := (∑ p ∈ P, f p) / P.card

/-- Twice the empirical convolution is almost linear if its test discrepancy is small. -/
def spinGap (P : Finset ℂ) (A C p : ℂ) :=
  (A * p + C * conj p) - 2 * empirical P (fun z => spin (p-z))

def Fits (P : Finset ℂ) (A C : ℂ) (r : ℝ) :=
  ∀ w : ℂ → ℝ, (∀ p ∈ P, |w p| ≤ 1) →
    ‖empirical P (fun p => spinGap P A C p * (w p : ℂ))‖ ≤ r

theorem gap_total (hu : Supports V U) :
    empirical P (fun p => spinGap P (labelMoment V M 1 / P.card)
      (labelMoment V M 2 / P.card) p * (w p : ℂ)) =
    (sideSum P V M U w - ∑ e ∈ P ×ˢ P, kernelPair w e) / (P.card : ℂ)^2 := by
  rw [side_identity hu, pair_identity, ← sum_sub_distrib, empirical, sum_div, sum_div]
  refine sum_congr rfl fun p _ => ?_
  unfold spinGap empirical
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem kernel_fit {c : ℝ} (hp : P.Nonempty)
    (hn : Isotropic P) (h : System P V E M t (2*q) ε) (hb : ∑ d ∈ V, M d ≤ c*P.card)
    (hdiam : ∀ p ∈ P, ∀ z ∈ P, ‖p-z‖ ≤ B) (hB : 0 ≤ B)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hq : 0 ≤ q) (hq' : q^2 ≤ 1) (ht : 0 ≤ t) :
    ∃ A C, ‖A‖ ≤ c ∧ ‖C‖ ≤ c ∧ Fits P A C (discrepancy t q ε B c) := by
  obtain ⟨U,hu⟩ := representatives h.labels
  have hn' : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  have ha (k : ℕ) : ‖labelMoment V M k / P.card‖ ≤ c := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
    exact (label_bound h hu k).trans hb
  refine ⟨_, _, ha 1, ha 2, ?_⟩
  intro w hw
  rw [gap_total hu, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact kernel_budget hn h hu hb hdiam hB he he' hq hq' ht hw

end BandGap

end Directions
