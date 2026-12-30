module

public import Lift30.Background.Groups.WeightPairs

/-!
# Total direction loss and marked diagonal products
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}

def lost (A : Finset G) := A.card.choose 2-(restricted A).card
def marked (A : Finset G) := ∑ z∈restricted A, diag A z

theorem marked_le (A : Finset G) : marked A≤A.card := by
  calc
    _ ≤ ∑ z∈A*A, diag A z := sum_le_sum_of_subset_of_nonneg (restricted_subset _)
      (fun _ _ _ => Nat.zero_le _)
    _ = _ := diag_sum A

theorem twice_pairs (n : ℕ) : 2*n.choose 2+n=n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem total (A : Finset G) :
    2*(restricted A).card+(∑ z∈A*A, excess A z)=2*A.card.choose 2 := by
  have he := sum_s A
  simp_rw [density] at he
  rw [sum_add_distrib,sum_add_distrib,diag_sum,sum_ite_mem,
    inter_eq_right.mpr (restricted_subset _),sum_const,smul_eq_mul] at he
  have := twice_pairs A.card
  omega

theorem loss_spec (A : Finset G) : (restricted A).card+lost A=A.card.choose 2 := by
  have := total A
  unfold lost
  omega

theorem excess_sum (A : Finset G) : ∑ z∈A*A, excess A z=2*lost A := by
  have := loss_spec A
  have := total A
  omega

theorem excess_le (A : Finset G) (z : G) : excess A z≤2*lost A := by
  by_cases hz : z∈restricted A
  · rw [←excess_sum]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (restricted_subset A hz)
  rw [excess,empty hz,card_empty]
  omega

end Pressure

end Directions
