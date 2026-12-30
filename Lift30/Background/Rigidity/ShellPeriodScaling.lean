module

public import Lift30.Background.Results.JamisonRootTranslations

/-!
# A fivefold dilation gives a second binary field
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
variable {u v : FieldFn G} {C : Set (Grid r)}
omit [DecidableEq G] [CommGroup G] in
theorem same_powers {X Y : Op G} (hc : Commute X Y) (he : X f=Y f) (k : ℕ) :
    (X^k) f=(Y^k) f := by
  induction k with
  | zero => rw [pow_zero,pow_zero]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,←mul_apply_eq_comp,(hc.pow_right k).eq,
      mul_apply_eq_comp,he,←mul_apply_eq_comp,←pow_succ]

omit [DecidableEq G] in
theorem Perfect.bound (h : Perfect T f) (V : Finset G) (k : ℕ) (x : G) :
    scan V k f x≤V.card := by
  rw [scan_apply]
  simpa only [nsmul_eq_mul,mul_one] using sum_le_card_nsmul V (fun a => f (x/a^k)) 1
    (fun _ _ => h.at_most _)

variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem shift_limit : massVal V=15 ∧ deltaVal V=25 := by
  have hl := (shell_limit s h).1
  rw [s.length] at hl
  rw [massVal,deltaVal]
  omega

theorem factor_five (hk : scan V k f=scan V 2 f) (x : G) :
    scan V (k*5) f x=3*f x ∨ scan V (k*5) f x=3*f x+5 := by
  have hc : Commute (2*scan V k-1) (shift V) := by
    rw [shift,two_mul,two_mul]
    have he := commute_scan V V k 2
    exact Commute.sub_left (Commute.sub_right ((he.add_left he).add_right (he.add_left he))
      (Commute.one_right _)) (Commute.one_left _)
  have hh : (2*scan V k-1) f=shift V f := by
    rw [shift,two_mul,two_mul,LinearMap.sub_apply,LinearMap.add_apply,hk]
    rfl
  have he := odd_prime_scan V k Nat.prime_five (by decide) f x
  rw [same_powers hc hh,show 5=3+2 by decide,recurrence s h,
    (shift_limit s h).1,(shift_limit s h).2] at he
  have h₁ := h.bound V (k*5) x
  rw [(shell_limit s h).1] at h₁
  have h₂ := flat V (k*5) f x h.pos
  have h₃ := h.at_most x
  have h₄ := h.pos x
  unfold Int.ModEq at he
  norm_num at he h₁
  omega

def alternate (V : Finset G) (f : FieldFn G) (x : G) :=
  (scan V 10 f x-3*f x)/5

theorem switch_eq (x : G) :
    scan V 10 f x=3*f x+5*alternate V f x := by
  have ht : scan V 10 f x=3*f x ∨ scan V 10 f x=3*f x+5 := factor_five s h (k:=2) rfl x
  rw [alternate]
  omega

theorem switch (x : G) : alternate V f x=0 ∨ alternate V f x=1 := by
  have ht : scan V 10 f x=3*f x ∨ scan V 10 f x=3*f x+5 := factor_five s h (k:=2) rfl x
  rw [alternate]
  omega

theorem new_tiling : Perfect (restricted V) (alternate V f) := by
  refine ⟨h.base,fun x => by have := switch s h x;omega,?_⟩
  funext x
  have he := congrFun (h.mass V 10) x
  rw [(shell_limit s h).1,funext (switch_eq s h)] at he
  have hv := h.total x
  simp only [scan_apply,sum_add_distrib,←mul_sum] at he hv ⊢
  omega

end Shell.Flow

end Directions
