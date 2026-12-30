module

public import Lift30.Background.Rigidity.QuadSumCancel

/-!
# Removing one layer of a weighted simplex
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

def row (d : ℕ) := (range (d+1)).sigma (fun i => range (i+1))

theorem row_card (d : ℕ) : 2*(row d).card=(d+1)*(d+2) := by
  simp only [row,card_sigma,card_range,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  have h := sum_range_id_mul_two (d+1)
  rw [show d+1-1=d by omega] at h
  rw [mul_comm 2,add_mul,h]
  ring

def slice (N s : ℕ) := (ways N s 4 2 2 1).filter fun p => p.1=0

theorem slice_card {s : ℕ} (hs : s≤N) :
    2*(slice N s).card=((N-s)/2+1)*((N-s)/2+2) := by
  rw [←row_card]
  congr 1
  refine card_bij (fun p _ => (⟨p.2.1+p.2.2.1,p.2.1⟩ : Slot)) ?_ ?_ ?_
  · rintro ⟨x,y,z,w⟩ h
    simp only [slice,mem_filter,ways,area_mem] at h
    simp only [row,mem_sigma,mem_range]
    omega
  · rintro ⟨x,y,z,w⟩ h ⟨a,b,c,d⟩ h' he
    simp only [slice,mem_filter,ways,area_mem] at h h'
    simp at he
    simp only [Prod.mk.injEq]
    omega
  rintro ⟨i,j⟩ h
  simp only [row,mem_sigma,mem_range] at h
  refine ⟨(0,j,i-j,N-s-2*i),?_,?_⟩
  · simp only [slice,mem_filter,ways,area_mem,and_true]
    omega
  simp [show j+(i-j)=i by omega]

theorem tile_step (N s : ℕ) :
    tile N s=(slice N s).card+tile N (s+4) := by
  let R := (ways N s 4 2 2 1).filter fun p => 0<p.1
  have h : R.card=tile N (s+4) := by
    unfold tile
    refine change_coord (fun x y z w => (x-1,y,z,w)) (fun x y z w => (x+1,y,z,w)) ?_ ?_ ?_ ?_
    all_goals
      intro x y z w
      simp only [R,mem_filter,ways,area_mem,use4,Prod.mk.injEq,and_true]
      omega
  rw [←h]
  apply split_region
  all_goals
    intro x y z w
    simp only [slice,R,mem_filter,ways,area_mem]
    omega

end Turn.Parts

end Directions
