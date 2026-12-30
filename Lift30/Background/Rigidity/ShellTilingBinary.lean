module

public import Lift30.Background.Rigidity.ShellTilingDilation

/-!
# No vertex sees more than one nearby center at any coprime scale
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
structure ShellSet (V : Finset G) : Prop where
  large : 8≤V.card
  inv : ∀ {a}, a∈V → a⁻¹∈V
  distinct : ∀ {a}, a∈V → a≠a⁻¹
  miss : ∀ {a}, a∈V → a*a∉restricted V
  simple : ∀ {a}, a≠1 → Pressure.excess V a=0

omit [DecidableEq G] in
theorem Perfect.at_most (h : Perfect T f) (x : G) : f x≤1 := by
  have hh := single_le_sum (s:=T) (f:=fun y => f (x/y^1)) (fun _ _ => h.pos _) h.base
  rw [←scan_apply,h.eqn,pow_one,div_one] at hh
  exact hh

omit [DecidableEq G] in
theorem appears (hp : ∀ y, 0≤f y) (ha : a∈V) (hx : 0<f (x/a^k)) :
    0<scan V k f x := by
  rw [scan_apply]
  exact hx.trans_le (single_le_sum (f:=fun y => f (x/y^k)) (fun _ _ => hp _) ha)

omit [DecidableEq G] in
theorem find_step (hx : 0<scan V k f x) : ∃ a∈V, 0<f (x/a^k) := by
  rw [scan_apply] at hx
  by_contra! hh
  exact hx.not_ge (sum_nonpos hh)

variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem one_tip (hk : scan (restricted V) k f=fun _ => 1) (ha : a∈V) (hb : b∈V)
    (hx : 0<f (x/a^k)) (hy : 0<f (x/b^k)) : a=b := by
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset G).card<V.card from lt_of_le_of_lt card_le_two
      (by have := s.large;omega))
  simp only [mem_insert,mem_singleton,not_or] at hn
  have he (y : G) : x*c^k/(c*y)^k=x/y^k := by
    rw [mul_pow,div_mul_eq_div_div,mul_div_cancel_right]
  have hv := h.exclusive hk (mul_mem_restricted hc ha hn.1) (mul_mem_restricted hc hb hn.2)
    (x:=x*c^k) (by rwa [he]) (by rwa [he])
  exact mul_left_cancel hv

theorem binary (hk : scan (restricted V) k f=fun _ => 1) (x : G) :
    scan V k f x=0 ∨ scan V k f x=1 := by
  have hp := flat V k f x h.pos
  by_cases hx : 0<scan V k f x
  · obtain ⟨a,ha,hh⟩ := find_step hx
    right
    have hv (b) (hb : b∈V) (hn : b≠a) : f (x/b^k)=0 := by
      have hm := h.pos (x/b^k)
      by_contra he
      exact hn (one_tip s h hk hb ha (show 0<f (x/b^k) by omega) hh)
    rw [scan_apply,sum_eq_single_of_mem a ha hv]
    have := h.at_most (x/a^k)
    omega
  omega

end Shell.Flow

end Directions
