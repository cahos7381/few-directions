module

public import Directions.Occupancy.ViewBudget
public import Directions.Occupancy.HullFull

/-!
# A convex subset of order n^(3/4) forces almost all points onto a conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {P S O A B : Finset ℂ} {i j k L b : ℕ} {I : Finset ℕ} {p q : ℂ}

variable {C : ℕ}

theorem Scene.large_conic (a : Scene S P (slopeSet P)) (hg : General P) (hc : 0 < C) (hn : budget C ≤ P.card)
    (hm : (slopeSet P).card ≤ 2*P.card) (hv : P.card ≤ C*(S.card+1)+1) :
    ∃ q : Coeff, q ≠ 0 ∧ 12*P.card < 13*(locus P q).card := by
  by_contra! h
  let I := range (S.card-2)
  have hI : ∀ i ∈ I, i+2 < S.card := by intro i hi;have := mem_range.mp hi;omega
  obtain ⟨O,ho,hO,hf⟩ := a.majority (b := (P.card+12)/13) hI
    (fun q hq => by have := h q hq;omega)
  have hm' : P.card ≤ 13*O.card := by omega
  let J := 1000000*C^2
  let L := 34*C
  let b := O.card/J+1
  have hL : 0 < L := by unfold L;positivity
  obtain ⟨B,hB,hc',ht⟩ := a.peel hg ho hf (levels hc hn hm' (J := J) (b := b) rfl rfl).1
  have hv' : P.card ≤ C*(I.card+4) := by
    have hh : S.card+1+1 ≤ I.card+4 := by unfold I;rw [card_range];omega
    have he := Nat.mul_le_mul_left C hh
    rw [mul_add C _ 1,mul_one] at he
    omega
  exact conflict hc hn hm' hm hv' rfl rfl rfl ht
    (a.lower ho hB hI hL) (a.upper ho hB hI hc' hL)

variable {V : Finset ℂ}

theorem large_conic (hc : 0 < C) (hn : budget C ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (ha : P.card ≤ C*V.card+1) :
    ∃ A ⊆ P, OnConic A ∧ 12*P.card < 13*A.card := by
  obtain ⟨F,hF⟩ := shear_separates P
  have hv' : ∀ x ∈ V.image F, Vertex (V.image F) x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hv y hy).image_affine F
  have hs' := image_mono F hs
  have hh : 0 < V.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at ha
    have := large hc hn
    omega
  have he := card_image_of_injective P F.injective
  have he' := card_image_of_injective V F.injective
  obtain ⟨S,hS,hcard,⟨g⟩⟩ := polygon ((hg.mono hs).image_affine F) hv'
    (hF.mono (coe_subset.mpr hs')) (by omega)
  let a : Scene S (P.image F) (slopeSet (P.image F)) := Scene.of_polygon g (hS.trans hs') hF
  obtain ⟨q,hq,hu⟩ := a.large_conic (hg.image_affine F) hc (by rwa [he])
    (le_trans card_image_le (by rwa [card_codes_affine,←card_lines,he]))
    (by rwa [he,hcard,he'])
  refine ⟨_,?_,(conic_locus (S := P.image F) hq).image_affine F.symm,?_⟩
  · have := image_mono F.symm (locus_subset (P.image F) q)
    rwa [image_affine_symm] at this
  rwa [card_image_of_injective _ F.symm.injective,←he]

theorem alternatives (hc : 0 < C) (hn : budget C ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (ha : P.card ≤ C*V.card+1) : ∃ F : PlaneMap, Alternatives (P.image F) := by
  obtain ⟨A,hA,hq,h⟩ := large_conic hc hn hg hm hs hv ha
  have := large hc hn
  exact alternatives_of_large_conic hg hA hq (by omega) (by omega)

end Views

end Directions
