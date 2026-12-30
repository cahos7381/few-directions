module

public import Lift30.Background.Orders.SharedSeparate

/-!
# Quantitative gaps in the order and the size of the common part
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem Near.price_floor (a : Near P Q A B n D C₀) (i : Poles (P ∪ Q) (A ∪ B) I D)
    (h : ℕ) :
    h+D*n ≤ price P Q A B I h + n+2*(D-1)^2+(D-1) := by
  have hs (p) (hp : p ∈ I) : n ≤ (domain P Q A B p).card + (2*(D-1)+1) := by
    have := a.sizes
    have := a.two
    rcases mem_union.mp (a.info i hp).1 with hp|hp
    · have h : B ⊆ domain P Q A B p := fun _ hx => domain_mem.mpr (.inl (.inl ⟨hp,hx⟩))
      have := card_le_card h
      omega
    have h : A ⊆ domain P Q A B p := fun _ hx => domain_mem.mpr (.inl (.inr ⟨hp,hx⟩))
    have := card_le_card h
    omega
  have hf := sum_le_sum hs
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,i.count] at hf
  have ht : D-1+1 = D := by have := a.two;omega
  unfold price
  linarith only [hf,congrArg (· * n) ht]

theorem Near.limits (a : Near P Q A B n D C₀) (l : Layers A B h 1 v) :
    h + (D*n - (crossCodes P Q).card) ≤ n+30*(D-1)^2+9*(D-1) ∧
    (D*n - (crossCodes P Q).card) ≤ 30*(D-1)^2+11*(D-1)+1 := by
  obtain ⟨I,i⟩ := a.poles
  have := a.tariff l i
  have := a.price_floor i h
  have := a.limit
  have := a.two
  have := a.sizes
  have := l.short
  omega

theorem Near.saving (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) :
    h + (D*n - (crossCodes P Q).card) + 9*(D-1) ≤ n+30*(D-1)^2 := by
  obtain ⟨I,i⟩ := a.poles
  have := a.lower l i
  have := a.price_floor i h
  have := a.limit
  omega

theorem Near.close (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Even h) :
    n + (D*n - (crossCodes P Q).card) + 5*(D-1) ≤ (P ∩ Q).card + 30*(D-1)^2+2 ∧
      2 ≤ (P ∩ Q).card := by
  have hs : B ⊆ roots h := by
    intro x hx
    rw [mem_roots l.pos,l.swap.pow hx,hh.neg_one_pow]
  have hm := card_le_card (union_subset l.roots hs)
  rw [card_roots l.pos] at hm
  have := card_union_add_card_inter A B
  have := card_le_card (inter_subset_inter a.left a.swap.left)
  have := a.saving l
  have := a.sizes
  have := a.two
  have := a.arithmetic
  have := Nat.pow_le_pow_left (show D-1 ≤ D by omega) 2
  omega

theorem Near.odd_inter (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hh : Odd h) :
    P ∩ Q ⊆ {0} := by
  intro p hp
  obtain ⟨hp,hq⟩ := mem_inter.mp hp
  rw [mem_singleton]
  by_contra hn
  have he := (a.shared l hp hq hn).symm.trans (a.odd_phase l hh)
  exact Nat.not_even_iff_odd.mpr hh (phase_even (unit_ne l.unit') he)

theorem Near.gap (a : Near P Q A B n D C₀) (l : Layers A B h 1 v) :
    ((P ∩ Q).card ≤ 1 ∨
      n + (D*n - (crossCodes P Q).card) + 5*(D-1) ≤ (P ∩ Q).card + 30*(D-1)^2+2) := by
  by_cases he : (1:ℂ)^h = (-v)^h
  · rcases Nat.even_or_odd h with hh|hh
    · exact Or.inr (a.close (l.align he) hh).1
    exact Or.inl ((card_le_card (a.odd_inter l hh)).trans (card_singleton _).le)
  left
  rw [disjoint_iff_inter_eq_empty.mp (a.separate l he).2.2.1]
  simp

end Duo

end Directions
