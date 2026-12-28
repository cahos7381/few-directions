module

public import Directions.Reduction.JamisonComplexSections

/-!
# The exact polynomial part of an odd projected moment
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Lancet

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P S A B : Finset ℂ} {x y t z : ℂ} {d : ℝ} {m n l k r : ℕ}

/-- Divide the odd moment by the full, squarefree direction polynomial. -/
def quotient (P : Finset ℂ) (k r : ℕ) :=
  moment P k r / packet (slopeSet P)

theorem direction_dvd (hp : Regular P) (hk : Odd k) (r : ℕ) :
    packet (slopeSet P) ∣ moment P k r := by
  unfold packet
  apply Finset.prod_dvd_of_coprime
  · exact fun a _ b _ hn => isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn))
  exact fun _ hd => dvd_iff_isRoot.mpr (odd_node hp hd hk r)

theorem exact_division (hp : Regular P) (hk : Odd k) (r : ℕ) :
    packet (slopeSet P) * quotient P k r = moment P k r :=
  EuclideanDomain.mul_div_cancel' (packet_ne _) (direction_dvd hp hk r)

theorem degree_with_order (hp : Regular P) (hk : Odd k) {r : ℕ}
    (he : quotient P k r ≠ 0) :
    (quotient P k r).natDegree + (lines P).card ≤ r + deficit P * k := by
  have h := moment_bound hp k r
  rw [← exact_division hp hk,natDegree_mul (packet_ne _) he,packet_degree,
    Turn.slope_count hp, Nat.add_comm (lines P).card] at h
  exact h

theorem quotient_degree (hp : Regular P) (hk : Odd k) (r : ℕ) :
    (quotient P k r).natDegree ≤ r + deficit P * k - (lines P).card := by
  by_cases he : quotient P k r = 0
  · simp [he]
  have := degree_with_order hp hk he
  omega

/-- In the cubic case this is exactly the signed degree shift 3n−3−2m. -/
theorem cube_degree (hp : Regular P) (hn : 0 < P.card) (r : ℕ) :
    (quotient P 3 r).natDegree ≤ r + 2*(lines P).card + 3 - 3*P.card := by
  have h := Jet.count hp hn
  rw [Turn.slope_count hp] at h
  have hd := quotient_degree hp (by decide : Odd 3) r
  omega

theorem cube_zero (hp : Regular P) (hs : r + 2*(lines P).card + 3 < 3*P.card) :
    quotient P 3 r = 0 := by
  have h := Jet.count hp (by omega)
  rw [Turn.slope_count hp] at h
  by_contra he
  have hd := degree_with_order hp (by decide : Odd 3) he
  omega

end Lancet

end Directions
