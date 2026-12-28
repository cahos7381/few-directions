module

public import Directions.NearMinimum.ExtraRowsBudget

/-!
# A density-dependent bound valid even above one row per point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

def depth (d k : ℕ) := k/d+1

def spaces (d k D : ℕ) := d*(D-depth d k)/k

def cap (d k D : ℕ) :=
  if D < depth d k then 0 else max 1 (2*spaces d k D)

def capLimit (d k D : ℕ) :=
  max (threshold d D 0) (rowLimit d D (ratio d D) (depth d k))

theorem depth_bound (hd : 0<d) (hk : 0<k) (h : d*depth d k+k*t ≤ d*D) :
    depth d k ≤ D ∧ t ≤ spaces d k D := by
  have ht := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h) hd
  refine ⟨ht,?_⟩
  rw [spaces,Nat.le_div_iff_mul_le hk,Nat.mul_sub,mul_comm t k]
  omega

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem cap_bound (hn : rowLimit d D Q (depth d k) < P.card) (hD : 0<D) (hd : 0<d)
    (hk : 0<k) (hr : k*P.card ≤ d*I.card) :
    P.card ≤ X.card + cap d k D := by
  by_cases hx : P.card ≤ X.card
  · exact hx.trans (Nat.le_add_right ..)
  have hp : 0<P.card := by omega
  have hi : 0<I.card := Nat.pos_of_mul_pos_left ((Nat.mul_pos hk hp).trans_le hr)
  have hl : k/d*P.card ≤ I.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_div_le k d)).trans hr
  obtain ⟨h₀,h₁⟩ := depth_bound hd hk (a₀.price hn hD (by omega) hr hl hi)
  rw [cap,ite_eq_right (not_lt.mpr h₀)]
  exact (orbit_size a₀.cfg.gen a₀.sub h₁).1

end Stage

end CompleteViews

end Directions
