module

public import Addenda.Results.RadiusCount

/-!
# Complete classification for a translated vertex and a rational observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Radius Directions.Torsion

variable {x y z : ℂ} {h l : ℕ} {j : ℚ}

/-- The odd divisor can be composite. The endpoints have unrestricted
orders and may be chosen independently. -/
theorem direction_radius_match (hz : z^h = 1) (hp : 0 < h)
    (hl : Odd l) (hd : l ∣ orderOf z) (hb : 525 < l)
    (hj : j ≠ 0) (hj' : j^2 ≠ 1)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1) :
    ray (x+1+z) = ray (y+j) ↔
    ((x = -z ∨ x = conj z) ∧ (y = 1 ∨ y = -1)) ∨
    (x = 1 ∧ ((j = 2 ∧ y = z) ∨ (j = -2 ∧ y = -z))) ∨
    (x = z ∧ ((j = 1/2 ∧ y = z) ∨ (j = -(1/2) ∧ y = -z))) := by
  have H : High z l := High.of_large hl hb (fun _ h => hd.trans (orderOf_dvd_of_pow_eq_one h))
  have J := Regular.val hj hj'
  change torsion x at hx
  change torsion y at hy
  rw [ray_eq_iff (H.nonzero (Conductor.pow_unit hp hz) hx.norm) (J.nz hy.norm)]
  exact H.contact J hx ⟨h,hp,hz⟩ hy

/-- The only extra direction occurs at one of the four rational values
±2 and ±1/2. In particular, the intersection is always nonempty. -/
theorem direction_radius_count (hz : z^h = 1) (hp : 0 < h)
    (hl : Odd l) (hd : l ∣ orderOf z) (hb : 525 < l)
    (hj : j ≠ 0) (hj' : j^2 ≠ 1) :
    let S := wheel 1 (-(1+z)) ∩ wheel 1 (-j)
    S.Finite ∧ S.ncard = if j = 2 ∨ j = -2 ∨ j = 1/2 ∨ j = -(1/2) then 2 else 1 := by
  have H : High z l := High.of_large hl hb (fun _ h => hd.trans (orderOf_dvd_of_pow_eq_one h))
  exact H.count ⟨h,hp,hz⟩ (Regular.val hj hj')

end Directions
