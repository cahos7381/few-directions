module

public import Directions.NearMinimum.SpreadLoss

/-!
# Bounding discarded incidences by the density of observations on a conic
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

def fee (m n r : ℕ) := 4*n*r^2*m^2

theorem charge_loss {a d t : ℕ} (hm : 8*n ≤ m)
    (hd : d ≤ t*a) (ha : 128*r^2*n^2*d ≤ m^3) :
    fee m n r*d ≤ m^3*(r^2*a+n*(t*t-t)) := by
  unfold fee
  by_cases h : 4*n*t ≤ m
  · calc
      _ ≤ 4*n*r^2*m^2*(t*a) := Nat.mul_le_mul_left _ hd
      _ = (4*n*t)*(m^2*(r^2*a)) := by ring
      _ ≤ m*(m^2*(r^2*a)) := Nat.mul_le_mul_right _ h
      _ = m^3*(r^2*a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have ht : 2 ≤ t := by
    by_contra! hh
    have h' := Nat.mul_le_mul_left (4*n) (show t ≤ 1 by omega)
    omega
  have he : t*t ≤ 2*(t*t-t) := by have := Nat.mul_le_mul_left t ht;omega
  have hx : m^2 ≤ 32*n^2*(t*t-t) := by
    calc
      _ ≤ (4*n*t)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 16*n^2*(t*t) := by ring
      _ ≤ 16*n^2*(2*(t*t-t)) := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  calc
    _ ≤ 4*n*r^2*(32*n^2*(t*t-t))*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = 128*r^2*n^2*d*(n*(t*t-t)) := by ring
    _ ≤ m^3*(n*(t*t-t)) := Nat.mul_le_mul_right _ ha
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left ..)

def allowance (a : Diagram P I) (X : Finset ℂ) (m n : ℕ) :=
  m^3*(I.card^2*X.card+n*(pool a X).card)

def Diffuse (a : Diagram P I) (V : ℕ → Finset ℂ) (n : ℕ) :=
  ∀ z : Coeff, z ≠ 0 → 128*I.card^2*n^2*joint a V (locus P z) ≤ (mass I V)^3

theorem spend (a : Diagram P I) (hf : Diffuse a V n) (hm : 8*n ≤ mass I V)
    (hx : X ⊆ P) (hz : z ≠ 0) (hh : (locus X z).Nonempty) :
    allowance a (X \ locus X z) (mass I V) n +
      fee (mass I V) n I.card*loss a V X z ≤ allowance a X (mass I V) n := by
  have hl := charge_loss hm (loss_size a V X z)
    ((Nat.mul_le_mul_left _ (loss_le a V hx z)).trans (hf z hz))
  have he := use_pair a hx hz hh
  rw [←offDiag_card] at hl
  have ht := card_sdiff_add_card_eq_card (locus_subset X z)
  unfold allowance
  apply le_trans (Nat.add_le_add (le_refl _) hl)
  rw [←mul_add,add_add_add_comm,←mul_add,ht,←mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _)

end Spread

end Views

end Directions
