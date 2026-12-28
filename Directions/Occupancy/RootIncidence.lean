module

public import Directions.Occupancy.TangentChords
public import Directions.Occupancy.Rigidity
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Root endpoints and their chord involution
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Apex

def edge (j : ℕ) : ℂ := exp (2*Real.pi*I / (j : ℂ))

variable {j : ℕ}

theorem edge_root (hj : 0 < j) : IsPrimitiveRoot (edge j) j :=
  isPrimitiveRoot_exp _ hj.ne'

end Apex

variable {h : ℕ} {x y z p c : ℂ}

open Chord

namespace Chord

theorem through_unique (hp : ‖p‖ ≠ 1) (hx : ‖x‖ = 1)
    (hy : Through p x y) (hz : Through p x z) : y = z := by
  have hn : x*conj p-1 ≠ 0 := by
    intro he
    have e := congrArg norm (sub_eq_zero.mp he)
    rw [norm_mul,hx,norm_conj,one_mul,norm_one] at e
    exact hp e
  apply mul_left_cancel₀ hn
  unfold Through at hy hz
  linear_combination hy-hz

end Chord

theorem Chord.through_partner (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1) :
    Through p x (partner p x) := by
  have he := incidence hx (show x ≠ p from fun e => hp (e ▸ hx))
  rw [mul_comm (partner p x)] at he
  exact he

theorem Chord.Through.partner_eq (hc : Through p x y) (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1) :
    partner p x = y := through_unique hp hx (through_partner hx hp) hc

namespace Solo

theorem rotate_through (hu : ‖c‖ = 1) (hc : Through p x y) :
    Through (c*p) (c*x) (c*y) := by
  rw [Through,map_mul]
  unfold Through at hc
  linear_combination c*hc + (c*x*y*conj p)*unit_conj hu

end Solo

namespace Polar

/-- Endpoints of non-diametral chords or tangents. Both ends of a
nondegenerate chord are counted. -/
def hits (h : ℕ) (p : ℂ) := (roots h).filter fun x =>
  partner p x ∈ roots h ∧ partner p x ≠ -x

theorem mem_hits : x ∈ hits h p ↔ x ∈ roots h ∧ partner p x ∈ roots h ∧ partner p x ≠ -x :=
  mem_filter

theorem different {p w : ℂ} (hs : Through p x y) (ht : Through p z w)
    (hz : z ≠ x) (hz' : z ≠ y) : x*y ≠ z*w := by
  intro h
  have he : x+y = z+w := by rw [←hs,←ht,h]
  apply mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hz')
  linear_combination h - z*he


end Polar

end Directions
