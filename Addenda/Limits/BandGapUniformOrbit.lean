module

public import Addenda.Limits.BandGapUniformSeparation

/-!
# Packing disjoint rotations into the finite group of roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

variable {x y a b w z : ℂ} {k h : ℕ}

theorem turn_packing (hh : 0 < h) (hs : S ⊆ roots h)
    (hw : w ∈ roots h) (hpos : 0 < ‖w-1‖)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ ‖w-1‖) :
    turns w * S.card ≤ h := by
  let f := fun t : ℕ × ℂ => w^(2*t.1) * t.2
  let X := Finset.range (turns w) ×ˢ S
  have hf : Set.MapsTo f (↑X : Set (ℕ × ℂ)) ↑(roots h) := by
    rintro ⟨i,x⟩ hx
    have he := (mem_product.mp hx).2
    change w^(2*i)*x ∈ roots h
    rw [mem_roots hh, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      (mem_roots hh).mp hw, (mem_roots hh).mp (hs he), one_pow, one_mul]
  have hi : Set.InjOn f (↑X : Set (ℕ × ℂ)) := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    obtain ⟨hi,hx⟩ := mem_product.mp hx
    obtain ⟨hj,hy⟩ := mem_product.mp hy
    have hu := roots_unit hh hw
    change w^(2*i)*x = w^(2*j)*y at he
    rcases lt_trichotomy i j with hlt|rfl|hgt
    · exact (separated_turns hu hpos hlt (mem_range.mp hj)
        (roots_unit hh (hs hy)) (hd _ hx _ hy) he).elim
    · have hn : w ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
      rw [mul_left_cancel₀ (pow_ne_zero _ hn) he]
    exact (separated_turns hu hpos hgt (mem_range.mp hi)
      (roots_unit hh (hs hx)) (hd _ hy _ hx) he.symm).elim
  have he := card_le_card_of_injOn f hf hi
  rw [show X = Finset.range (turns w) ×ˢ S from rfl,
    card_product, card_range, card_roots hh] at he
  exact he

end BandGap

end Directions
