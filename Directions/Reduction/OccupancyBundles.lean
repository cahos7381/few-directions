module

public import Directions.Reduction.OccupancyGeneralWeight

/-!
# Finite clusters with disjoint directional ranges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

/-- A directional range at a site direction d receives all crossing slopes of a
strictly separated split of the mass on any line with that direction. -/
def represents (P V : Finset ℂ) (w : ℂ → ℕ) (F : ℂ → Finset ℂ) : Prop :=
  ∀ d∈codes V, ∀ S ⊆ V, 2 ≤ S.card →
    (∀ x∈S, ∀ y∈S, det (axis d) x = det (axis d) y) →
    ∃ A ⊆ P, ∃ B ⊆ P, A.Nonempty ∧ B.Nonempty ∧
      Disjoint (convexHull ℝ (A : Set ℂ)) (convexHull ℝ (B : Set ℂ)) ∧
      (∑ x∈S, w x) ≤ A.card + B.card ∧ Third.crossCodes A B ⊆ F d

variable {F : ℂ → Finset ℂ}

theorem represented (hg : General P) (hr : represents P V w F) :
    capacity V w (fun d => (F d).card+1) := by
  intro d hd S hs hn h
  obtain ⟨A,hA,B,hB,ha,hb,h₁,h₂,h₃⟩ := hr d hd S hs hn h
  exact h₂.trans ((across hg hA hB ha hb h₁).trans (Nat.add_le_add_right (card_le_card h₃) _))

theorem total_range (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P) :
    (∑ d∈codes V, ((F d).card+1)) ≤ (lines P).card + (lines V).card := by
  rw [sum_add_distrib,← card_biUnion hd,sum_const,smul_eq_mul,mul_one,card_lines,card_lines]
  exact Nat.add_le_add_right (card_le_card (biUnion_subset.mpr hs)) _

theorem clusters (hg : General P) (hn : ¬Collinear ℝ (V : Set ℂ)) (hu : unweighted V)
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P) :
    8*(∑ x∈V, w x) ≤ 5*((lines P).card + (lines V).card) := by
  exact (weighted hn hu (represented hg hr)).trans (Nat.mul_le_mul_left 5 (total_range hd hs))

theorem clusters_general (hg : General P) (hv : General V) (hn : 3 ≤ V.card)
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P) :
    2*(∑ x∈V, w x) ≤ (lines P).card + (lines V).card := by
  exact (weighted_general hv hn (represented hg hr)).trans (total_range hd hs)

end Occupancy
end Directions
