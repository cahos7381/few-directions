module

public import Directions.NearMinimum.WireHeavy

/-!
# Integer incidence estimates in the middle range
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

variable {α β C T D L : ℕ}

structure Adequate (s α β C n r : ℕ) : Prop where
  size : 128*C^3≤r
  scale : (128*C)^s*n^β≤r^(s-2*α)*n^(2*α)

namespace Adequate
variable (h : Adequate s α β C n r) (hI : Rich.Input s α β C)
include h hI

theorem positive : 0<r := by
  have := h.size
  have h₁ := Nat.pow_le_pow_left hI.min 3
  omega

theorem count (ht : r≤T) (he : T^s*N^α≤C^s*n^β ∨ T^3*N≤C^3*n^2) :
    128*T^3*N ≤ r*n^2 := by
  rcases he with hs|hs
  · have hm := hI.exp
    have ha := hI.pow
    have h₀ : 0<T := (h.positive hI).trans_le ht
    apply Tenth.monotone_pow ha.ne'
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h₀ (s-3*α))
    calc
      _ = 128^α*(T^s*N^α) := by
        rw [mul_pow,mul_pow,←pow_mul,show s=3*α+(s-3*α) from by omega]
        rw [pow_add]
        simp only [show 3*α+(s-3*α)-3*α=s-3*α by omega]
        ring
      _ ≤ 128^s*(C^s*n^β) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hs
      _ = (128*C)^s*n^β := by rw [mul_pow,mul_assoc]
      _ ≤ r^(s-2*α)*n^(2*α) := h.scale
      _ = (r*n^2)^α*r^(s-3*α) := by
        rw [mul_pow,←pow_mul,show s-2*α=α+(s-3*α) by omega,pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 128 hs).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ h.size)

end Adequate

theorem medium (hP : Regular P) (hI : Rich.Input s α β C)
    (h : Adequate s α β C P.card r) (ht : r≤T) (hu : T^2≤10000*P.card) :
    128*T^3*(family P T).card ≤ r*P.card^2 := by
  have hc : C≤T := by
    have ht' := Nat.pow_le_pow_right (show 0<C by have := hI.min;omega) (by decide : 1≤3)
    rw [pow_one] at ht'
    have := h.size
    omega
  apply h.count hI ht
  apply hI.bound P (family P T) T hP.sep hc hu
  intro X hx
  obtain ⟨hf,hs⟩ := in_family.mp hx
  exact ⟨Or.inl ⟨hP.gen.mono hf.sub,hf.equation⟩,by omega⟩

end Wiring

end Directions
