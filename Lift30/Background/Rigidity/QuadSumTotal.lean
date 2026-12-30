module

public import Lift30.Background.Rigidity.QuadSumRefine

/-!
# The twelve shifted partition terms and the sharp boundary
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

def classCount (N t : ℕ) :=
  part N (7*t-2)+part N (7*t)+part N (7*t+2)+part N (8*t-5)+
  2*part N (8*t-4)+part N (8*t-3)+part N (8*t-2)+part N (8*t)+
  part N (9*t-7)+part N (9*t-6)+part N (9*t-5)

theorem peak_shapes (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    ((peak g N t).image affineClass).card=classCount N t := by
  rw [geometric_count ht hp hg,split_all ht,early_short ht,early_middle ht,early_far ht,
    late_short ht,late_middle ht,late_far ht,refine_4,refine_3,refine_2]
  unfold classCount part
  rw [show 8*t-5+1=8*t-4 by omega,show 8*t-5+2=8*t-3 by omega,show 8*t-5+3=8*t-2 by omega,
    show 9*t-7+1=9*t-6 by omega,show 9*t-7+2=9*t-5 by omega]
  omega

theorem part_lt {s : ℕ} (h : N<s) : part N s=0 := by
  unfold part
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y,z,w⟩ hx
  rw [ways,area_mem] at hx
  omega

theorem part_self (N : ℕ) : part N N=1 := by
  apply card_eq_one.mpr
  refine ⟨(0,0,0,0),?_⟩
  ext ⟨x,y,z,w⟩
  simp only [ways,area_mem,mem_singleton,Prod.mk.injEq]
  omega

theorem sharp (ht : 3≤t) : classCount (7*t-2) t=if t=3 then 2 else 1 := by
  unfold classCount
  by_cases he : t=3
  · subst t
    norm_num [part_self,part_lt (N:=19) (s:=20) (by decide),
      part_lt (N:=19) (s:=21) (by decide),
      part_lt (N:=19) (s:=22) (by decide),
      part_lt (N:=19) (s:=23) (by decide),
      part_lt (N:=19) (s:=24) (by decide)]
  simp (disch := omega) [he,part_self,part_lt]

end Turn.Parts

end Directions
