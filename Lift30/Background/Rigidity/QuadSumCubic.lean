module

public import Lift30.Background.Rigidity.QuadSumSlice

/-!
# A cubic with four residues for a single tile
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

theorem tile_lt {s : ℕ} (h : N<s) : tile N s=0 := by
  unfold tile
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y,z,w⟩ hx
  rw [ways,area_mem] at hx
  omega

def piece (q r : ℕ) := (q+1)*(q+2)*(4*q+3+6*r)

theorem tile_val (N : ℕ) (q : ℕ) {s r : ℕ} (hr : r≤1) (hs : s≤N)
    (hd : (N-s)/2=2*q+r) : 6*tile N s=piece q r := by
  induction q generalizing s with
  | zero =>
    rw [tile_step,tile_lt (by omega : N<s+4),add_zero,show 6=3*2 by rfl,
      mul_assoc,slice_card hs,hd]
    interval_cases r <;> decide
  | succ q ih =>
    have h := ih (s:=s+4) (by omega) (by omega)
    rw [tile_step,mul_add,h,show 6=3*2 by rfl,mul_assoc,slice_card hs,hd]
    unfold piece
    interval_cases r <;> ring

def cubic (N s : ℕ) :=
  if s≤N then piece ((N-s)/4) (((N-s)/2)%2)/6 else 0

theorem tile_eq (N s : ℕ) : tile N s=cubic N s := by
  unfold cubic
  split
  · rename_i h
    have he := tile_val N ((N-s)/4) (r:=((N-s)/2)%2) (by omega) h (by omega)
    omega
  exact tile_lt (by omega)

/-- The exact number of affine classes. Uses a constant number of integer operations. -/
def formula (N t : ℕ) :=
  cubic N (7*t-2)+cubic N (7*t+1)+cubic N (8*t-5)+2*cubic N (8*t-4)+
  cubic N (8*t-1)+cubic N (9*t-7)+cubic N (9*t-6)

theorem closed (ht : 3≤t) (N : ℕ) : classCount N t=formula N t := by
  rw [cancel ht]
  simp only [tile_eq,formula]

end Turn.Parts

end Directions
