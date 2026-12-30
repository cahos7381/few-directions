module

public import Lift30.Background.Rigidity.QuadSumParity

/-!
# Refining weighted counts to partitions with parts at most four
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

def part (N s : ℕ) := (ways N s 4 3 2 1).card

theorem refine_z (S : Finset Quad) (n : ℕ) (hn : 0<n) (f : ℕ → ℕ)
    (h : ∀ r, r<n → (S.filter fun p => p.2.2.1%n=r).card=f r) :
    S.card=∑ r∈range n, f r := by
  rw [card_eq_sum_card_fiberwise (t:=range n) (f:=fun p : Quad => p.2.2.1%n)
    (s:=S) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hn))]
  exact sum_congr rfl fun r hr => h r (mem_range.mp hr)

theorem refine_4 (N s : ℕ) :
    (ways N s 3 2 1 1).card=part N s+part N (s+1)+part N (s+2)+part N (s+3) := by
  rw [refine_z _ 4 (by decide) (fun r => part N (s+r)) ?_]
  · simp [sum_range_succ]
  intro r hr
  unfold part
  refine change_coord (fun x y z w => (z/4,x,y,w)) (fun x y z w => (y,z,4*x+r,w)) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [mem_filter,ways,area_mem,use4,Prod.mk.injEq,true_and,and_true]
    omega

theorem refine_3 (N s : ℕ) :
    (ways N s 4 2 1 1).card=part N s+part N (s+1)+part N (s+2) := by
  rw [refine_z _ 3 (by decide) (fun r => part N (s+r)) ?_]
  · simp [sum_range_succ]
  intro r hr
  unfold part
  refine change_coord (fun x y z w => (x,z/3,y,w)) (fun x y z w => (x,z,3*y+r,w)) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [mem_filter,ways,area_mem,use4,Prod.mk.injEq,true_and,and_true]
    omega

theorem refine_2 (N s : ℕ) :
    (ways N s 3 2 2 1).card=part N s+part N (s+2) := by
  rw [refine_z _ 2 (by decide) (fun r => part N (s+2*r)) ?_]
  · simp [sum_range_succ]
  intro r hr
  unfold part
  refine change_coord (fun x y z w => (z/2,x,y,w)) (fun x y z w => (y,z,2*x+r,w)) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [mem_filter,ways,area_mem,use4,Prod.mk.injEq,true_and,and_true]
    omega

end Turn.Parts

end Directions
