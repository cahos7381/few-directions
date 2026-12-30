module

public import Directions.Conic.JamisonCompletion
public import Directions.Occupancy.Intersections
public import Lift30.Background.Structure.MirrorArc
public import Lift30.Background.Structure.StableUnion

/-!
# A second moment bound for arcs seen by exceptional observers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

theorem expense (S : ℂ → Finset ℂ) (R : ℂ → ℂ → Prop)
    (hs : ∀ p ∈ O, S p ⊆ U)
    (hl : ∀ p ∈ O, s ≤ (S p).card)
    (hu : ∀ p ∈ O, (S p).card ≤ v)
    (he : ∀ p ∈ O, (O.filter (R p)).card ≤ W)
    (hm : ∀ p ∈ O, ∀ q ∈ O, ¬ R p q → (S p ∩ S q).card ≤ M) :
    O.card * s^2 ≤ U.card * (M*O.card + W*v) := by
  by_cases h : O.card = 0
  · simp only [h, zero_mul, Nat.zero_le]
  have hx (p) (hp : p ∈ O) :
      (∑ q ∈ O, (S p ∩ S q).card) ≤ M*O.card + W*v := by
    calc
      _ ≤ ∑ q ∈ O, (M + if R p q then v else 0) := by
        refine sum_le_sum fun q hq => ?_
        split
        · exact le_trans (le_trans (card_le_card inter_subset_left) (hu p hp)) (by omega)
        exact (hm p hp q hq (by assumption)).trans (by omega)
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
          mul_comm O.card]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (he p hp)) _
  have hy : O.card*s ≤ ∑ p ∈ O, (S p).card := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum hl
  have hz := (Nat.pow_le_pow_left hy 2).trans
    ((Incidence.cauchy O U S hs).trans (Nat.mul_le_mul_left _ (sum_le_sum hx)))
  rw [sum_const,smul_eq_mul] at hz
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  convert hz using 1 <;> ring

end Ray

end Directions
