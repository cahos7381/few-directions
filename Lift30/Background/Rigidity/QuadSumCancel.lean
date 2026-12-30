module

public import Lift30.Background.Rigidity.QuadSumFree

/-!
# Eliminate the period three contribution in the class count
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

def tile (N s : ℕ) := (ways N s 4 2 2 1).card

theorem exchange (N s : ℕ) :
    part N s+part N (s+1)+part N (s+2)=tile N s+tile N (s+1) := by
  rw [←refine_3,refine_z _ 2 (by decide) (fun r => tile N (s+r)) ?_]
  · simp [sum_range_succ]
  intro r hr
  unfold tile
  refine change_coord (fun x y z w => (x,y,z/2,w)) (fun x y z w => (x,y,2*z+r,w)) ?_ ?_ ?_ ?_
  all_goals
    intro x y z w
    simp only [mem_filter,ways,area_mem,use4,Prod.mk.injEq,true_and,and_true]
    omega

theorem group_first (N s : ℕ) :
    part N s+part N (s+2)+part N (s+4)=tile N s+tile N (s+3) := by
  have ha := exchange N s
  have hb := exchange N (s+1)
  have hc := exchange N (s+2)
  norm_num [Nat.add_assoc] at hb hc
  omega

theorem group_next (N s : ℕ) :
    part N s+2*part N (s+1)+part N (s+2)+part N (s+3)+part N (s+5)=
      tile N s+2*tile N (s+1)+tile N (s+4) := by
  have ha := exchange N s
  have hb := exchange N (s+1)
  have hc := exchange N (s+2)
  have hd := exchange N (s+3)
  norm_num [Nat.add_assoc] at hb hc hd
  omega

theorem cancel (ht : 3≤t) (N : ℕ) : classCount N t=
    tile N (7*t-2)+tile N (7*t+1)+tile N (8*t-5)+2*tile N (8*t-4)+
    tile N (8*t-1)+tile N (9*t-7)+tile N (9*t-6) := by
  have h₁ := group_first N (7*t-2)
  have h₂ := group_next N (8*t-5)
  have h₃ := exchange N (9*t-7)
  rw [show 7*t-2+2=7*t by omega,
    show 7*t-2+3=7*t+1 by omega,
    show 7*t-2+4=7*t+2 by omega] at h₁
  rw [show 8*t-5+1=8*t-4 by omega,
    show 8*t-5+2=8*t-3 by omega,
    show 8*t-5+3=8*t-2 by omega,
    show 8*t-5+4=8*t-1 by omega,
    show 8*t-5+5=8*t by omega] at h₂
  rw [show 9*t-7+1=9*t-6 by omega,
    show 9*t-7+2=9*t-5 by omega] at h₃
  unfold classCount
  omega

end Turn.Parts

end Directions
