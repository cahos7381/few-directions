module

public import Lift30.Background.Rigidity.ShellTilingMoments

/-!
# Finding a common zero by counting in a single translated shell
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
omit [DecidableEq G] in
theorem Perfect.gap (h : Perfect T f) (hl : 2*V.card+1<T.card) (k l : ℕ) :
    ∃ x, f x=0 ∧ scan V k f x=0 ∧ scan V l f x=0 := by
  by_contra! he
  have ht : scan T 1 (fun _ => 1) 1 ≤
      scan T 1 (fun z => f z+scan V k f z+scan V l f z) 1 := by
    rw [scan_apply,scan_apply]
    apply sum_le_sum
    intro a _
    have hf := h.pos (1/a^1)
    have hk := flat V k f (1/a^1) h.pos
    have hm := flat V l f (1/a^1) h.pos
    specialize he (1/a^1)
    omega
  rw [scan_const,scan_add,scan_add,h.mass,h.mass,h.eqn] at ht
  simp only [mul_one] at ht
  omega

variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem mod_three (x : G) :
    2*(V.card:ZMod 3)^2+4*V.card-2+scan V 4 f x+
        2*((V.card:ZMod 3)-2)*scan V 2 f x+((V.card:ZMod 3)-2)*((V.card:ZMod 3)-1)*f x=
    2+(scan V 2 f x:ZMod 3)+((V.card:ZMod 3)-2)*f x := by
  have he := prime_scan V 1 Nat.prime_three (scan V 1 f) x
  rw [show 1*3=3 by decide,exchange,triple s h s.three,square s h.eqn,
    ←mul_apply_eq_comp,←pow_succ,fourth s h] at he
  have hh := (ZMod.intCast_eq_intCast_iff _ _ _).mpr he
  push_cast at hh
  exact hh

theorem residue : (V.card:ZMod 3)=2 := by
  obtain ⟨x,h₀,h₂,h₄⟩ := h.gap s.sparse 2 4
  have he := mod_three s h x
  rw [h₀,h₂,h₄] at he
  simp only [Int.cast_zero,mul_zero,add_zero] at he
  exact (show ∀ z : ZMod 3, 2*z^2+4*z-2=2 → z=2 by decide) _ he

theorem match_four : scan V 4 f=scan V 2 f := by
  funext x
  have he := mod_three s h x
  rw [residue s h] at he
  have hv : (scan V 4 f x:ZMod 3)=(scan V 2 f x:ZMod 3) := by
    have hd : (12:ZMod 3)=0 := by decide
    linear_combination he-hd
  have hm := (ZMod.intCast_eq_intCast_iff _ _ 3).mp hv
  rcases binary s h (h.dilate (by decide) s.four) x with h₄|h₄ <;>
    rcases binary s h (h.dilate (by decide) s.two) x with h₂|h₂ <;>
    rw [h₄,h₂] at hm ⊢ <;> exact absurd hm (by decide)

end Shell.Flow

end Directions
