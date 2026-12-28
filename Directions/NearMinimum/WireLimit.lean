module

public import Directions.NearMinimum.WireExplicit
public import Directions.NearMinimum.RichLimit

/-!
# Conditional extension with any exponent below eleven seventeenths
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

variable {a₀ d₀ : ℕ}

theorem absorb {u v c : ℕ} (hd : 0<d₀) (ha : a₀*u+1≤v*d₀)
    (hl : 0<n) (hn : (c*11^u)^d₀≤n) (hk : k^d₀≤n^a₀) :
    c*(k+10)^u≤n^v := by
  have h₁ : (max k 1)^d₀ ≤ n^a₀ := by
    rcases le_total k 1 with h|h
    · rw [max_eq_right h,one_pow];exact Nat.one_le_pow _ _ hl
    rwa [max_eq_left h]
  apply Tenth.monotone_pow hd.ne'
  calc
    _ ≤ (c*(11*max k 1)^u)^d₀ := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
    _ = (c*11^u)^d₀*((max k 1)^d₀)^u := by rw [mul_pow 11,←mul_assoc,mul_pow,pow_right_comm]
    _ ≤ n*(n^a₀)^u := Nat.mul_le_mul hn (Nat.pow_le_pow_left h₁ _)
    _ = n^(a₀*u+1) := by rw [pow_succ,pow_mul,mul_comm]
    _ ≤ n^(v*d₀) := Nat.pow_le_pow_right hl ha
    _ = _ := pow_mul ..

theorem limit (h : Rich.FiveParameter) (hd : 0<d₀) (ha : 17*a₀<11*d₀) :
    ∃ N : ℕ, 0<N ∧ ∀ (P : Finset ℂ) (k : ℕ), N≤P.card → k^d₀≤P.card^a₀ →
      General P → (lines P).card≤P.card+k →
      ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card := by
  let L := 2*a₀+1
  have hl : 0<L := Nat.succ_pos _
  obtain ⟨b,hb,hs⟩ := h L hl
  let C := 100*b
  let u := 17*L+2
  have hu : a₀*u+1≤11*L*d₀ := by
    have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ha)
    have he : 2*a₀+1=L := rfl
    unfold u
    linarith only [hh,he]
  let D := 256*C^3*1000
  let B := (128*C)^(21*L)*2000^u
  refine ⟨(D*11^1)^d₀+(B*11^u)^d₀+1,Nat.succ_pos _,?_⟩
  intro P k hn hk hg hm
  apply polynomial_range (hs.input hl hb) (by omega) _ hg hm
  constructor
  · have he := absorb (u:=1) (v:=1) (c:=D) hd (by omega) (by omega)
      (by omega : (D*11^1)^d₀≤P.card) hk
    rw [pow_one,pow_one] at he
    rw [span,←mul_assoc]
    exact he
  have he := absorb (u:=u) (v:=11*L) (c:=B) hd hu (by omega)
    (by omega : (B*11^u)^d₀≤P.card) hk
  rw [show 21*L-2*(2*L-1)=u by unfold u;omega,
    show 21*L-10*L=11*L by omega,span,←mul_assoc 2 1000,mul_pow (2*1000),←mul_assoc]
  exact he

end Wiring

end Directions
