module

public import Lift30.Background.Results.JamisonRootCount

/-!
# Finite sums of translations acting on arbitrary integer valued functions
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
abbrev FieldFn (G : Type*) := G → ℤ
abbrev Op (G : Type*) := Module.End ℤ (FieldFn G)

def step (a : G) : Op G where
  toFun f x := f (x/a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def scan (V : Finset G) (k : ℕ) : Op G := ∑ a∈V, step (a^k)

omit [DecidableEq G]
theorem step_mul (a b : G) : step a*step b=step (a*b) := by
  apply LinearMap.ext
  intro f
  funext x
  change f (x/a/b)=f (x/(a*b))
  rw [div_mul_eq_div_div]

theorem step_one : step (1:G)=1 := by
  apply LinearMap.ext
  intro f
  funext x
  change f (x/1)=f x
  rw [div_one]

theorem step_pow (a : G) (p : ℕ) : step a^p=step (a^p) := by
  induction p with
  | zero => rw [pow_zero,pow_zero,step_one]
  | succ p ih => rw [pow_succ,pow_succ,ih,step_mul]

theorem commute_step (a b : G) : Commute (step a) (step b) := by
  unfold Commute SemiconjBy
  rw [step_mul,step_mul,mul_comm]

theorem commute_scan (V T : Finset G) (i j : ℕ) : Commute (scan V i) (scan T j) := by
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  exact fun _ _ => commute_step ..

theorem scan_apply (V : Finset G) (k : ℕ) (f : FieldFn G) (x : G) :
    scan V k f x=∑ a∈V, f (x/a^k) := by
  unfold scan
  rw [LinearMap.sum_apply,Finset.sum_apply]
  rfl

theorem exchange (V T : Finset G) (i j : ℕ) (f : FieldFn G) :
    scan V i (scan T j f)=scan T j (scan V i f) := by
  exact congrArg (fun m : Op G => m f) (commute_scan V T i j).eq

theorem scan_const (V : Finset G) (i : ℕ) (d : ℤ) :
    scan V i (fun _ => d)=(fun _ => (V.card:ℤ)*d) := by
  funext x
  rw [scan_apply,sum_const,nsmul_eq_mul]

theorem scan_power (V : Finset G) (i l : ℕ) (f : FieldFn G)
    (he : scan V i f=fun _ => (1:ℤ)) :
    ((scan V i)^(l+1)) f=(fun _ => (V.card:ℤ)^l) := by
  induction l with
  | zero => rw [pow_zero,pow_one,he]
  | succ l ih => rw [pow_succ',mul_apply_eq_comp,ih,scan_const,pow_succ' (V.card:ℤ)]

theorem scan_add (V : Finset G) (i : ℕ) (f g : FieldFn G) (x : G) :
    scan V i (fun z => f z+g z) x=scan V i f x+scan V i g x := by
  simp only [scan_apply,sum_add_distrib]

end Shell.Flow

end Directions
