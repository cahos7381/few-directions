module

public import Directions.Margin.Mantle27TorusPlace

/-!
# Concrete localization and the tests for being a unit
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Place

variable (M : Place) {x y : ℂ}

def localRing : Subring ℂ where
  carrier := {x | ∃ a ∈ O, ¬ M.small a ∧ a*x ∈ O}
  zero_mem' := ⟨1,O.one_mem,M.one,by simp⟩
  one_mem' := ⟨1,O.one_mem,M.one,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,ha',hx⟩ ⟨b,hb,hb',hy⟩
    refine ⟨a*b,O.mul_mem ha hb,M.outside_mul ha hb ha' hb',?_⟩
    rw [show a*b*(x+y) = b*(a*x)+a*(b*y) by ring]
    exact O.add_mem (O.mul_mem hb hx) (O.mul_mem ha hy)
  mul_mem' := by
    rintro x y ⟨a,ha,ha',hx⟩ ⟨b,hb,hb',hy⟩
    refine ⟨a*b,O.mul_mem ha hb,M.outside_mul ha hb ha' hb',?_⟩
    rw [mul_mul_mul_comm]
    exact O.mul_mem hx hy
  neg_mem' := by
    rintro x ⟨a,ha,ha',hx⟩
    exact ⟨a,ha,ha',by rw [mul_neg];exact O.neg_mem hx⟩

theorem extends_O : O ≤ M.localRing := fun _ hx => ⟨1,O.one_mem,M.one,by rwa [one_mul]⟩

theorem inv_mem (hx : x ∈ O) (hh : ¬ M.small x) : x⁻¹ ∈ M.localRing :=
  ⟨x,hx,hh,by rw [mul_inv_cancel₀ (M.outside_ne hh)];exact O.one_mem⟩

theorem nonsmall (hn : x ≠ 0) (hu : x⁻¹ ∈ M.localRing) : ¬ M.small x := by
  rintro h
  obtain ⟨a,_,ha',hm⟩ := hu
  exact ha' (by simpa only [mul_assoc,inv_mul_cancel₀ hn,mul_one] using M.mul hm h)

theorem half_absent : (2:ℂ)⁻¹ ∉ M.localRing :=
  fun h => M.nonsmall (by norm_num) h M.two

theorem nonzero_product {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O)
    (h : ¬ M.small (x*y)) : ¬ M.small x ∧ ¬ M.small y :=
  ⟨fun hs => h (by rw [mul_comm];exact M.mul hy hs),fun hs => h (M.mul hx hs)⟩

theorem nonzero_power {n : ℕ} (hx : x ∈ O) (hn : ¬ M.small x) :
    ¬ M.small (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact M.one
  | succ n ih =>
    rw [pow_succ]
    exact M.outside_mul (O.pow_mem hx n) hx ih hn

theorem nonzero_one_sub_of_small (hx : M.small x) : ¬ M.small (1-x) := by
  intro h
  exact M.one (by simpa using M.add h hx)

theorem nat_outside (n : ℕ) (hn : Odd n) : ¬ M.small (n:ℂ) :=
  M.nonsmall (by exact_mod_cast hn.pos.ne') (M.extends_O (odd_inv_mem hn))

end Dyadic.Place

end Directions.Biquad
