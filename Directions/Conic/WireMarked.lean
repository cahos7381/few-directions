module

public import Directions.Conic.WireSplit

/-!
# An incidence bound for conics with many marked points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L : ℕ}

theorem marked_incidence (hP : Regular P) (hu : 0<u) (ht : u^2≤36*P.card) :
    (litFamily P u).card*u^3≤127000000*P.card^2 := by
  obtain ⟨G⟩ := hP.board
  let U := litFamily P u
  let σ : Survey P U := ⟨hP,G,fun _ h => (family_lit.mp h).1⟩
  have h (X) (hx : X∈U) := (family_lit.mp hx).2
  change U.card*u^3≤_
  by_cases hw : U.card≤u
  · have hh := σ.bound h (by decide : 0<1) (by simpa)
    have he := Nat.mul_le_mul hh ht
    linarith only [he,Nat.zero_le (P.card^2)]
  let J := Nat.sqrt (U.card/u)
  have h₁ : J^2*u≤U.card :=
    (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have h₂ : U.card<(J+1)^2*u := by
    exact (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_sqrt' _)
  have hj : 0<J := by
    by_contra! hn
    rw [show J=0 by omega] at h₂
    norm_num at h₂
    omega
  have hl := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (show J+1≤2*J by omega) 2)
  have h₃ : (J+1)^2*u≤4*U.card := by linarith only [hl,h₁]
  have hh := σ.bound h (by omega : 0<J+1) h₂.le
  apply Nat.le_of_mul_le_mul_left _ (show 0<U.card by omega)
  have he := (Nat.mul_le_mul_right u (Nat.pow_le_pow_left hh 2))
  linarith only [he,Nat.mul_le_mul_left (P.card^2) h₃,Nat.zero_le (P.card^2*U.card)]

end Wiring

end Directions
