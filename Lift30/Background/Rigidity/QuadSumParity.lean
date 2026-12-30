module

public import Lift30.Background.Rigidity.QuadSumWays

/-!
# The middle region is one partition family, with a parity bit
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
def link (t : ℕ) : Change := fun x y z w =>
  (2+x+y+z,t-2+w/2+x+(if w%2=0 then 0 else 1+y),
    x+(if w%2=0 then y else 0),w/2)

def unlink (t : ℕ) : Change := fun i j k v =>
  let q := j-(t-2+v)
  if q≤k then (q,k-q,i-(2+k),2*v) else (k,q-k-1,i-(q+1),2*v+1)

theorem late_middle (ht : 3≤t) (N : ℕ) :
    (zone N t A₂ (B₂ t)).card=(ways N (7*t-2) 4 3 2 1).card := by
  symm
  refine change_coord (link t) (unlink t) ?_ ?_ ?_ ?_
  · intro x y z w
    simp only [link,zone_mem,ways,area_mem,budget,A₂,B₂]
    split <;> omega
  · intro i j k v
    simp only [unlink,zone_mem,ways,budget,A₂,B₂]
    split <;> simp only [area_mem] <;> omega
  · intro x y z w
    simp only [ways,area_mem,link,unlink,use4]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  intro i j k v
  simp only [zone_mem,budget,A₂,B₂,unlink,use4,link]
  split <;> simp only [Prod.mk.injEq]
  all_goals split <;> omega

end Turn.Parts

end Directions
