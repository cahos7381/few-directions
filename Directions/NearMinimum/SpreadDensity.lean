module

public import Directions.NearMinimum.SpreadLength

/-!
# Arbitrary dense relations and the cost of missing observations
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
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}

theorem plentiful_of_density (hg : 0<g) (hn : 10^10*g^2 ≤ n) (hr : 16*g ≤ r)
    (hh : r*n ≤ 2*g*m) : Plentiful m r n := by
  have hp : 0<g^2 := pow_pos hg _
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hg
    linarith only [Nat.mul_le_mul_right n hr,hh]
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [Nat.mul_le_mul_left (r^2*n) hn,Nat.pow_le_pow_left hh 2,Nat.zero_le (r^2*n*g^2)]

theorem scale_mass (h : Expanded m K r n) (g : ℕ) : Expanded (g*m) (g^2*K) r n := by
  rcases h with h|h|h
  · left;linarith only [Nat.mul_le_mul_left (g^2) h]
  · right;left;linarith only [Nat.mul_le_mul_left (g^2) h]
  right;right;linarith only [Nat.mul_le_mul_left (g^18) h]

theorem Diagram.density (a : Diagram P I) (ho : O ⊆ P) (hg : 0<g) (hn : 10^10*g^2 ≤ O.card)
    (hr : 16*g≤I.card) (hs : ∀ i ∈ I, V i ⊆ O) (hu : a.Clean V)
    (hm : I.card*O.card ≤ 2*g*mass I V) :
    (∃ z : Coeff, z ≠ 0 ∧ I.card*O.card < 1024*g^3*joint a V (locus P z)) ∨
      Diverse (g^2*(a.spectrum V).card) I.card O.card := by
  have hn' : 0<O.card := lt_of_lt_of_le (by positivity) hn
  have hr' : 0<I.card := by omega
  rcases a.expansion ho hn' hr' hs hu (plentiful_of_density hg hn hr hm) with ⟨z,hz,h⟩|h
  · refine Or.inl ⟨z,hz,?_⟩
    by_contra! he
    linarith only [Nat.mul_lt_mul_of_pos_left h (pow_pos hg 3),Nat.pow_le_pow_left hm 3,
      Nat.mul_le_mul_left (I.card^2*O.card^2) he]
  rw [mul_assoc] at hm
  exact Or.inr ((scale_mass h g).dense hn' hr' hm)

theorem half_total (he : r*n ≤ g*m) (hh : 8*(g^2*h) ≤ r) (hg : 0<g)
    (hl : 4*b*(g*h) ≤ r) (hm : m ≤ N + (1+b)*(h*n)) : r*n ≤ 2*g*N := by
  have hg' : g ≤ g^2 := by nlinarith
  have hu : g*h ≤ g^2*h := Nat.mul_le_mul_right _ hg'
  linarith only [he,Nat.mul_le_mul_left g hm,Nat.mul_le_mul_right n hh,Nat.mul_le_mul_right n hl,
    Nat.mul_le_mul_right n hu,Nat.zero_le (r*n)]

end Spread

end Views

end Directions
