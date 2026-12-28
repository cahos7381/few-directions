module

public import Directions.Occupancy.OccupancyFaces

/-!
# Interior points in the convex hull of a marked subset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem both_counts (P V : Finset ℂ) (hs : V ⊆ P) :
    (∑ x∈P, ∑ a∈V, weight V x a) = ∑ d∈codes P, ∑ a∈V, cost P V d a := by
  rw [sum_comm (s:=codes P)]
  unfold cost
  simp_rw [sum_comm (s:=codes P) (t:=P)]
  rw [sum_comm (s:=P) (t:=V)]
  refine sum_congr rfl ?_
  intro a ha
  refine sum_congr rfl ?_
  intro x hx
  exact (cost_sum hx (hs ha) V).symm

theorem bonus_bound (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) :
    P.card * (V.card-2) + ∑ x∈P, bonus V x ≤ (lines P).card * (V.card-2) := by
  have hl := sum_le_sum (s:=P) (fun x hx => lower hg hs hx (by omega : 2 ≤ V.card))
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,both_counts _ _ hs] at hl
  have hu := sum_le_card_nsmul (codes P) (fun d => ∑ a∈V, cost P V d a)
    (2*(V.card-2)) (fun _ hd => upper hg hs hn hd)
  rw [smul_eq_mul,← card_lines] at hu
  linarith only [hl,hu]

/-- Count only unmarked points in the ambient interior of the marked hull. -/
def inner (P V : Finset ℂ) := (P \ V).filter fun x => x ∈ interior (convexHull ℝ (V : Set ℂ))

def marked (V : Finset ℂ) := V.filter fun x => x ∈ interior (convexHull ℝ (V : Set ℂ))

theorem bonus_total (hs : V ⊆ P) :
    ∑ x∈P, bonus V x = 2*(inner P V).card + (marked V).card := by
  rw [← sum_sdiff hs]
  have h₁ : ∑ x∈P \ V, bonus V x = 2*(inner P V).card := by
    unfold inner
    rw [mul_comm,← smul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl ?_
    intro x hx
    rw [bonus,ite_eq_right (mem_sdiff.mp hx).2]
  have h₂ : ∑ x∈V, bonus V x = (marked V).card := by
    rw [← Nat.cast_id (marked V).card,marked,← sum_boole]
    refine sum_congr rfl ?_
    intro x hx
    rw [bonus,ite_eq_left hx]
  rw [h₁,h₂]

theorem bound (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) :
    2*(inner P V).card + (marked V).card ≤ (V.card-2)*((lines P).card-P.card) := by
  have h := bonus_bound hg hs hn
  rw [bonus_total hs] at h
  rw [mul_comm (V.card-2),Nat.sub_mul _ _ (V.card-2)]
  omega

end Occupancy
end Directions
