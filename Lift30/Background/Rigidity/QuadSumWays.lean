module

public import Lift30.Background.Rigidity.QuadSumSplit

/-!
# Five changes of variables to weighted partitions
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
def ways (N s a b c d : ℕ) := area N fun x y z w => N=s+a*x+b*y+c*z+d*w

theorem early_short (ht : 3≤t) (N : ℕ) :
    (zone N t (A₁ t) (B₁ t)).card=(ways N (8*t-5) 3 2 1 1).card := by
  symm
  refine change_coord
    (fun x y z w => (x,y,t-1+x+z,t+y+w))
    (fun i j k v => (i,j,k-(t-1+i),v-(t+j))) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [zone_mem,ways,area_mem,budget,A₁,B₁,use4,Prod.mk.injEq,true_and]
    omega

theorem early_middle (ht : 3≤t) (N : ℕ) :
    (zone N t (A₁ t) (B₂ t)).card=(ways N (8*t-4) 4 3 2 1).card := by
  symm
  refine change_coord
    (fun x y z w => (x+1+y,t-2+z+x,t+x+y+w,z))
    (fun i j k v => (j-(t-2+v),i-(j-(t-2+v)+1),v,k-(t-1+i))) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [zone_mem,ways,area_mem,budget,A₁,B₂,use4,Prod.mk.injEq,true_and,and_true]
    omega

theorem early_far (ht : 3≤t) (N : ℕ) :
    (zone N t (A₁ t) (B₃ t)).card=(ways N (9*t-7) 4 2 1 1).card := by
  symm
  refine change_coord
    (fun x y z w => (x,2*t-2+x+y+w,t-1+x+z,y))
    (fun i j k v => (i,v,k-(t-1+i),j-(2*t-2+i+v))) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [zone_mem,ways,area_mem,budget,A₁,B₃,use4,Prod.mk.injEq,true_and,and_true]
    omega

theorem late_short (ht : 3≤t) (N : ℕ) :
    (zone N t A₂ (B₁ t)).card=(ways N (7*t) 3 2 2 1).card := by
  symm
  refine change_coord
    (fun x y z w => (2+x+y,z,x,t+z+w))
    (fun i j k v => (k,i-(2+k),j,v-(t+j))) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [zone_mem,ways,area_mem,budget,A₂,B₁,use4,Prod.mk.injEq,true_and]
    omega

theorem late_far (ht : 3≤t) (N : ℕ) :
    (zone N t A₂ (B₃ t)).card=(ways N (8*t) 4 3 2 1).card := by
  symm
  refine change_coord
    (fun x y z w => (2+x+y,2*t+x+y+z+w,x,z))
    (fun i j k v => (k,i-(2+k),v,j-(2*t-2+i+v))) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [zone_mem,ways,area_mem,budget,A₂,B₃,use4,Prod.mk.injEq,true_and,and_true]
    omega

end Turn.Parts

end Directions
