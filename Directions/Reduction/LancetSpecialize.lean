module

public import Directions.Reduction.LancetDivision

/-!
# All regular complex specializations of odd moment quotients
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

theorem packet_at (P : Finset ℂ) (t : ℂ) :
    plug t (packet (slopeSet P)) = (Vista.rays P).eval t := by
  rw [Vista.rays,eval_map]
  rfl

theorem factor_at (hp : Regular P) (hx : x ∈ P) (t : ℂ) :
    plug t (Jet.weight P x) * jac P t x = (Vista.rays P).eval t := by
  rw [← gaps_at, ← map_mul, fundamental hp hx, packet_at]

theorem jac_nonzero (hp : Regular P) (hx : x ∈ P)
    (ht : (Vista.rays P).eval t ≠ 0) : jac P t x ≠ 0 :=
  right_ne_zero_of_mul (show plug t (Jet.weight P x) * jac P t x ≠ 0 by
    rw [factor_at hp hx];exact ht)

theorem factor_away (hp : Regular P) (hx : x ∈ P)
    (ht : (Vista.rays P).eval t ≠ 0) :
    plug t (Jet.weight P x) = (Vista.rays P).eval t / jac P t x :=
  (eq_div_iff (jac_nonzero hp hx ht)).mpr (factor_at hp hx t)

theorem specialized (hp : Regular P) (hk : Odd k)
    (ht : (Vista.rays P).eval t ≠ 0) (r : ℕ) :
    plug t (quotient P k r) =
      ∑ x ∈ P, ((Vista.rays P).eval t)^(k-1) / (jac P t x)^k * (project t x)^r := by
  apply mul_left_cancel₀ ht
  rw [← packet_at, ← map_mul,exact_division hp hk,moment,map_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [map_mul,map_pow,map_pow,track_at,factor_away hp hx ht,packet_at,div_pow,
    ← mul_assoc,← mul_div_assoc _ ((Vista.rays P).eval t ^ (k-1)),← pow_succ', Nat.sub_add_cancel hk.pos]
  ring

theorem cube_at (hp : Regular P) (ht : t.im ≠ 0) (r : ℕ) :
    ((quotient P 3 r).map ofRealHom).eval t =
      ∑ x ∈ P, ((Vista.rays P).eval t)^2 / (jac P t x)^3 * (project t x)^r := by
  rw [eval_map]
  exact specialized hp (by decide : Odd 3) (Vista.ray_ne P ht) r

end Lancet

end Directions
