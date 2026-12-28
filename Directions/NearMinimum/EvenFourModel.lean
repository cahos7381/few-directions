module

public import Directions.NearMinimum.RimInterior
public import Directions.NearMinimum.OffFour

/-!
# The three families at the even boundary

Two noncentred configurations are joined by an explicitly parameterized
family of centred ones. Necessity for the centred case only needs
148 points. The unrestricted classification uses the conic reduction.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open EvenRim

variable {P : Finset ℂ} {z : ℂ}

def SignedPolygon (P : Finset ℂ) (z : ℂ) : Prop :=
  ∃ (F : PlaneMap) (d : ℂ) (f : ℂ → Bool), F z = 0 ∧
    d ∈ Pentagon.upper (P.card-1) ∧ d ≠ exceptional (P.card-1) ∧
    Signs (orderOf d) d (P.card-1) f ∧ P.image F = shape (P.card-1) f

theorem centred_four_even (hn : 148 ≤ P.card) (he : Even P.card) (hg : General P)
    (hi : SingleInterior P z) (hc : CentredEllipse P z) (hm : (lines P).card+4 = 2*P.card) :
    SignedPolygon P z := by
  have ho : Odd (P.card-1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
  obtain ⟨F,f,_,heq,hl⟩ := signed hg hi.1 hc hn hm he
  obtain ⟨d,g,hh,hh'⟩ := normalize ho hl
  rw [← heq,affineClass_image] at hh'
  obtain ⟨G,hG⟩ := affineClass_eq_iff.mp hh'.symm
  have hi' := hi.image_affine G
  rw [hG] at hi'
  have h0 := centre_only ho hi'
  rw [h0] at hi'
  exact ⟨G,d,g,h0,hh.top,hh.exclude ho (by omega) hi',hh.signs (step ho hh.top),hG⟩

theorem SignedPolygon.valid (hs : SignedPolygon P z) (hn : 6 ≤ P.card) (he : Even P.card) :
    General P ∧ SingleInterior P z ∧ CentredEllipse P z ∧ (lines P).card+4 = 2*P.card := by
  have ho : Odd (P.card-1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
  obtain ⟨F,d,f,hF,hd,hne,hf,h⟩ := hs
  obtain ⟨_,hg,hi,hc,hm⟩ := (hf.normal (step ho hd)).valid ho (by omega) hne
  rw [← h] at hg hi hm
  rw [card_lines_affine] at hm
  refine ⟨by simpa using hg.image_affine F.symm, SingleInterior.of_affine F (by rwa [hF]),?_,by omega⟩
  rw [← h,← hF] at hc
  simpa using hc.image F.symm

theorem centred_four_even_iff (hn : 148 ≤ P.card) (he : Even P.card) :
    (General P ∧ SingleInterior P z ∧ CentredEllipse P z ∧ (lines P).card+4 = 2*P.card) ↔
      SignedPolygon P z := by
  refine ⟨?_,fun h => h.valid (by omega) he⟩
  rintro ⟨hg,hi,hc,hm⟩
  exact centred_four_even hn he hg hi hc hm

theorem even_four_classification (hn : 60000 ≤ P.card) (he : Even P.card) :
    (General P ∧ SingleInterior P z ∧ (lines P).card+4 = 2*P.card) ↔
      SignedPolygon P z ∨ AtApex P z P.card ∨ AtApex P z (P.card-1) := by
  constructor
  · rintro ⟨hg,hi,hm⟩
    by_cases hc : CentredEllipse P z
    · exact Or.inl (centred_four_even (by omega) he hg hi hc hm)
    exact Or.inr (off_four hn hg hi hm.le hc).2
  intro h
  rcases h with h|h
  · obtain ⟨hg,hi,_,hm⟩ := h.valid (by omega) he
    exact ⟨hg,hi,hm⟩
  obtain ⟨hg,hi,_,hm⟩ := (off_four_iff hn).mpr ⟨he,h⟩
  exact ⟨hg,hi,hm⟩

end Directions
