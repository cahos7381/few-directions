module

public import Lift30.Background.Rigidity.ShellTilingBinary

/-!
# Equality of neighborhoods at distance one and three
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
variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem forced (ha : a∈V) (hx : 0<f (x/a^3)) (hb : b∈V) (hc : c∈V)
    (hn : b≠c) (ht : 0<f (x/a/(b*c))) : b=a⁻¹ ∨ c=a⁻¹ := by
  by_contra! he
  have h₁ : a/b∈restricted V := by
    rw [div_eq_mul_inv]
    exact mul_mem_restricted ha (s.inv hb) (fun h => he.1 (by rw [h,inv_inv]))
  have h₂ : c/a∈restricted V := by
    rw [div_eq_mul_inv]
    exact mul_mem_restricted hc (s.inv ha) he.2
  let y := x/(a*a)/b
  have hl : y/(a/b)^1=x/a^3 := by
    rw [pow_one,div_div_eq_mul_div,show y=x/(a*a)/b by rfl,div_mul_cancel,
      pow_succ,sq,←div_mul_eq_div_div]
  have hr : y/(c/a)^1=x/a/(b*c) := by
    rw [pow_one,div_div_eq_mul_div,show y=x/(a*a)/b by rfl,div_mul_eq_mul_div,
      div_mul_eq_div_div,div_mul_cancel,div_mul_eq_div_div]
  have hu := h.exclusive h.eqn h₁ h₂ (x:=y) (by rwa [hl]) (by rwa [hr])
  have hv := div_eq_div_iff_mul_eq_mul.mp hu
  exact s.miss ha (hv.symm ▸ mul_mem_restricted hc hb hn.symm)

theorem triple_step (ha : a∈V) (hx : 0<f (x/a^3)) : 0<scan V 1 f x := by
  have hh : 0<scan (restricted V) 1 f (x/a) := by rw [h.total];decide
  obtain ⟨z,hz,hv⟩ := find_step hh
  obtain ⟨b,hb,c,hc,hn,rfl⟩ := mem_restricted.mp hz
  rw [pow_one] at hv
  rcases forced s h ha hx hb hc hn hv with rfl|rfl
  · rw [div_mul_eq_div_div,div_inv_eq_mul,div_mul_cancel] at hv
    exact appears h.pos hc (by rwa [pow_one])
  rw [mul_comm b,div_mul_eq_div_div,div_inv_eq_mul,div_mul_cancel] at hv
  exact appears h.pos hb (by rwa [pow_one])

theorem triple (hp : Nat.Coprime 3 (restricted V).card) :
    scan V 3 f=scan V 1 f := by
  apply detect h.base 1 (by rw [h.mass,h.mass])
  intro x
  rcases binary s h (h.dilate (by decide) hp) x with hz|hz
  · rw [hz]
    exact flat _ _ _ _ h.pos
  obtain ⟨a,ha,hx⟩ := find_step (show 0<scan V 3 f x by omega)
  have := triple_step s h ha hx
  omega

end Shell.Flow

end Directions
