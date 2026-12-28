module

public import Directions.NearMinimum.SpreadExpansion

/-!
# The dense observation dichotomy and its balanced exponent
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

def Diverse (K r n : ℕ) : Prop :=
  n^2 ≤ 16*10^12*K ∨ r*n ≤ 16*10^12*K ∨ n^13*r^2 ≤ (16*10^12*K)^9

theorem dense_scale (hn : 10^10 ≤ n) (hr : 16 ≤ r) (hh : r*n ≤ 2*m) :
    Plentiful m r n := by
  constructor
  · linarith only [Nat.mul_le_mul_right n hr,hh]
  linarith only [Nat.mul_le_mul_left (r^2*n) hn,Nat.pow_le_pow_left hh 2,Nat.zero_le (r^2*n)]

theorem Expanded.dense (h : Expanded m K r n) (hn : 0<n) (hr : 0<r)
    (hh : r*n ≤ 2*m) : Diverse K r n := by
  rcases h with h|h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [Nat.pow_le_pow_left hh 2,h]
  · right;left
    apply Nat.le_of_mul_le_mul_left _ (show 0<r*n by positivity)
    linarith only [Nat.pow_le_pow_left hh 2,h]
  right;right
  apply Nat.le_of_mul_le_mul_left _ (show 0<n^5*r^16 by positivity)
  linarith only [Nat.pow_le_pow_left hh 18,h]

theorem Diagram.dense (a : Diagram P I) (ho : O ⊆ P) (hn : 10^10 ≤ O.card)
    (hr : 16≤I.card) (hs : ∀ i ∈ I, V i ⊆ O) (hu : a.Clean V)
    (hm : I.card*O.card ≤ 2*mass I V) :
    (∃ z : Coeff, z ≠ 0 ∧ I.card*O.card < 1024*joint a V (locus P z)) ∨
      Diverse (a.spectrum V).card I.card O.card := by
  have hn' : 0<O.card := by omega
  have hr' : 0<I.card := by omega
  rcases a.expansion ho hn' hr' hs hu (dense_scale hn hr hm) with ⟨z,hz,h⟩|h
  · refine Or.inl ⟨z,hz,?_⟩
    by_contra! he
    linarith only [h,Nat.pow_le_pow_left hm 3,Nat.mul_le_mul_left (I.card^2*O.card^2) he]
  exact Or.inr (h.dense hn' hr' hm)

/-- For n^(4/7) ≤ r ≤ n^(5/2) the incidence term is the smallest one. -/
theorem Diverse.middle (h : Diverse K r n) (hl : n^4 ≤ r^7) (hu : r^2 ≤ n^5) :
    n^13*r^2 ≤ (16*10^12*K)^9 := by
  rcases h with h|h|h
  · linarith only [Nat.mul_le_mul_left (n^13) hu,Nat.pow_le_pow_left h 9]
  · linarith only [Nat.mul_le_mul_left (n^9*r^2) hl,Nat.pow_le_pow_left h 9]
  exact h

end Spread

end Views

end Directions
