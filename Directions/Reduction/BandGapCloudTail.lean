module

public import Directions.Reduction.BandGapCloudWitness

/-!
# Normalization of a tail preserving all hypotheses under affine maps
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

variable {P : ℕ → Finset ℂ} {S : Finset ℂ} {K : Set ℂ} {B : ℝ}

theorem affine_tail (hg : ∀ i, General (P i))
    (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ (ψ : ℕ → ℕ) (G : ℕ → PlaneMap), StrictMono ψ ∧
      (∀ i, (moved P ψ G i).Nonempty) ∧ (∀ i, Regular (moved P ψ G i)) ∧
      (∀ i, Isotropic (moved P ψ G i)) ∧ (∀ i, ∀ p ∈ moved P ψ G i, ‖p‖ ≤ 512) ∧
      (∀ i, ¬ Chief (moved P ψ G i) 2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hsize.eventually (eventually_gt_atTop 2)).and
    (hc.and (hm (1/10) (by norm_num))))
  let ψ := fun i : ℕ => N+i
  have hψ : StrictMono ψ := fun i j h => Nat.add_lt_add_left h N
  have hn (i : ℕ) : 2 < (P (ψ i)).card := (hN (ψ i) (Nat.le_add_right N i)).1
  have hh (i : ℕ) : ((lines (P (ψ i))).card:ℝ) ≤ 8/5 * (P (ψ i)).card := by
    have h := (hN (ψ i) (Nat.le_add_right N i)).2.2
    linarith
  choose G hr hi hb using fun i => normalized_finite (hg (ψ i)) (hn i) (hh i)
  refine ⟨ψ,G,hψ,?_,hr,hi,hb,?_⟩
  · intro i
    rw [← card_pos,moved_card]
    exact lt_trans (by decide) (hn i)
  intro i h
  exact (hN (ψ i) (Nat.le_add_right N i)).2.1 (ViewPencils.pull_chief (G i) h)

theorem moved_size {φ : ℕ → ℕ} (F : ℕ → PlaneMap) (hφ : StrictMono φ)
    (hsize : Tendsto (fun i => (P i).card) atTop atTop) :
    Tendsto (fun i => (moved P φ F i).card) atTop atTop := by
  simp_rw [moved_card]
  exact hsize.comp hφ.tendsto_atTop

theorem moved_directions {φ : ℕ → ℕ} (F : ℕ → PlaneMap) (hφ : StrictMono φ)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (moved P φ F i)).card:ℝ) ≤ (3/2 + η) * (moved P φ F i).card := by
  intro η hη
  simp_rw [moved_card,moved_lines]
  exact hφ.tendsto_atTop.eventually (hm η hη)

end BandGap

end Directions
