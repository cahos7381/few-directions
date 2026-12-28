module

public import Directions.Occupancy.LooseFactor

/-!
# Removing observations collinear with two row vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Loose

open Corners Directions.ST

variable {S O : Finset ℂ} {I : Finset ℕ} {i j u v : ℕ} {B : ℕ → Finset ℂ}

variable (g : Polygon S)

def across (u v i : ℕ) := secant (g.v (i+u)) (g.v (i+v))

theorem re_ne (hu : u < v) (hv : v ≤ 2) (hi : i+2 < S.card) :
    (g.v (i+u)).re ≠ (g.v (i+v)).re := fun he =>
  g.ne (by omega : i+u < i+v) (by omega) (g.sep (g.mem _ (by omega)) (g.mem _ (by omega)) he)

theorem ordered (hu : u < v) (hv : v ≤ 2) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (hij : i < j) : across g u v i ≠ across g u v j := by
  intro he
  have h : Hit (across g u v j) (g.v (j+v)) := last_hit (re_ne g hu hv hj)
  rw [←he,across,secant_iff (re_ne g hu hv hi)] at h
  exact (g.oriented (i+u) (i+v) (j+v) (by omega) (by omega) (by omega)).ne' h

theorem small_incidence (L : Finset ℂ) (hl : L.card ≤ I.card)
    (hr : 10^13 ≤ I.card) (ho : I.card ≤ 3*O.card) :
    1000*inc O L ≤ I.card*O.card := by
  have h := incidence O L (by decide : 0 < 1000)
  have h₁ := Nat.mul_le_mul_right O.card hr
  have h₂ := Nat.mul_le_mul hl (hl.trans ho)
  have h₃ := hl.trans ho
  linarith only [h,h₁,h₂,h₃,Nat.zero_le O.card,Nat.zero_le (I.card*O.card)]

theorem across_size (hu : u < v) (hv : v ≤ 2) (hi : ∀ i ∈ I, i+2 < S.card)
    (hr : 10^13 ≤ I.card) (ho : I.card ≤ 3*O.card) :
    1000*(∑ i ∈ I, (O.filter (Hit (across g u v i))).card) ≤ I.card*O.card := by
  have hin : Set.InjOn (across g u v) ↑I := by
    intro i h j h' he
    rcases lt_trichotomy i j with ht|ht|ht
    · exact (ordered g hu hv (hi i h) (hi j h') ht he).elim
    · exact ht
    exact (ordered g hu hv (hi j h') (hi i h) ht he.symm).elim
  have h := small_incidence (I.image (across g u v)) card_image_le hr ho
  rwa [sum_lines,sum_image hin] at h

def Clean (i : ℕ) (p : ℂ) : Prop :=
  ¬Hit (across g 0 1 i) p ∧ ¬Hit (across g 0 2 i) p ∧ ¬Hit (across g 1 2 i) p

def cleaned (B : ℕ → Finset ℂ) (i : ℕ) := (B i).filter fun p =>
  ¬Hit (across g 0 1 i) p ∧ ¬Hit (across g 0 2 i) p ∧ ¬Hit (across g 1 2 i) p

theorem clean_count (hi : ∀ i ∈ I, i+2 < S.card)
    (hr : 10^13 ≤ I.card) (ho : I.card ≤ 3*O.card)
    (hb : ∀ i ∈ I, B i ⊆ O) (ht : (I.card-4)*O.card ≤ 2*∑ i ∈ I, (B i).card) :
    495*I.card*O.card ≤ 1000*∑ i ∈ I, (cleaned g B i).card := by
  have h (i) (h : i ∈ I) : (B i).card ≤ (cleaned g B i).card+
      (O.filter (Hit (across g 0 1 i))).card+(O.filter (Hit (across g 0 2 i))).card+
      (O.filter (Hit (across g 1 2 i))).card := by
    apply le_trans (card_le_card _) ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans
        (Nat.add_le_add (card_union_le ..) (le_refl _))) (le_refl _)))
    intro p hp
    simp only [cleaned,mem_union,mem_filter,hp,hb _ h hp,true_and]
    tauto
  have hc := sum_le_sum h
  simp only [sum_add_distrib] at hc
  have ht' := Nat.mul_le_mul_right O.card (show I.card ≤ I.card-4+4 by omega)
  have ht'' := Nat.mul_le_mul_right O.card hr
  linarith only [hc,ht,ht',ht'',across_size g (by decide : 0 < 1) (by decide) hi hr ho,
    across_size g (by decide : 0 < 2) (by decide) hi hr ho,
    across_size g (by decide : 1 < 2) (by decide) hi hr ho,Nat.zero_le O.card]

end Loose

end Directions
