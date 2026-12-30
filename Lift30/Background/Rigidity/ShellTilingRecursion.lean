module

public import Lift30.Background.Rigidity.ShellTilingVacancy

/-!
# An exact recurrence for all odd powers of a signed sum of translations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B T V : Finset G}
  {x y z a b c : G} {n k l p i j N r : ℕ}
variable {f g : FieldFn G}
open Pressure

def shift (V : Finset G) : Op G := 2*scan V 2-1

omit [DecidableEq G] in
theorem shift_at (V : Finset G) (f : FieldFn G) (x : G) :
    shift V f x=2*scan V 2 f x-f x := by
  rw [shift,two_mul,two_mul]
  rfl

def massVal (V : Finset G) : ℕ := 4*lost V+3
def deltaVal (V : Finset G) : ℕ := 8*lost V+1

variable (s : ShellSet V)
include s

theorem ShellSet.relation : massVal V^2=8*(restricted V).card+deltaVal V := by
  rw [massVal,deltaVal,s.area]
  ring

theorem shift_constant (i : ℕ) (c : ℤ) :
    (shift V^i) (fun _ => c)=fun _ => (massVal V:ℤ)^i*c := by
  induction i with
  | zero => rw [pow_zero,pow_zero,one_mul,one_apply_eq_self]
  | succ i hi =>
    rw [pow_succ',mul_apply_eq_comp,hi]
    funext x
    rw [shift_at,scan_const,pow_succ',s.length,massVal]
    push_cast
    ring

variable (h : Perfect (restricted V) f)
include h

theorem shift_sq : (shift V^2) f=(fun _ => (8:ℤ))+(deltaVal V:ℤ) • f := by
  have he := square s (h.dilate (by decide) s.two)
  rw [show 2*2=4 by decide,match_four s h] at he
  funext x
  rw [sq,mul_apply_eq_comp,shift_at,shift_at,shift,two_mul (scan V 2),LinearMap.sub_apply,
    LinearMap.add_apply,one_apply_eq_self,
    map_sub,map_add,Pi.sub_apply,Pi.add_apply,he,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,s.length,deltaVal]
  push_cast
  ring

theorem recurrence (i : ℕ) (x : G) :
    (shift V^(i+2)) f x=8*(massVal V:ℤ)^i+(deltaVal V:ℤ)*(shift V^i) f x := by
  rw [pow_add,mul_apply_eq_comp,shift_sq s h,map_add,map_smul,shift_constant s,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm _ (8:ℤ)]

end Shell.Flow

end Directions
