module

public import Directions.Occupancy.LookConflict
public import Directions.Occupancy.LookTrim
public import Directions.Occupancy.ThirdCross

/-!
# From a sublinear convex set to a conic through two thirds of the observers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {P S V : Finset ℂ} {I : Finset ℕ} {D : ℕ}

namespace Scene

variable {R : Finset ℝ} (a : Scene S P R)

theorem concentrated (hi : ∀ i ∈ I, i+2 < S.card)
    (ht : Set.InjOn (fun i => (a.shape i).t) ↑I)
    (hr : Scale.Range D P.card I.card) (hd : R.card ≤ 2*D*P.card) :
    ∃ z : Coeff, a.Popular I z ∧ 2*P.card ≤ 3*(locus P z).card := by
  by_contra! hu
  have hg := hr.big
  obtain ⟨O,ho,hO,hf⟩ := a.control (b := (P.card+2)/3) hi (by omega) (by omega)
    (fun q hq => by have := hu q hq;omega)
  have hm : P.card ≤ 3*O.card := by omega
  obtain ⟨J,H,k,L,p⟩ := Scale.parameters hr
  let b := O.card/J+1
  obtain ⟨h₁,h₂⟩ := Scale.split p hm (b := b) rfl
  obtain ⟨B,hB,hc,hb⟩ := a.protect hi (by omega) ho hf h₁
  let U := Loose.cleaned a.g B
  have hU (i) (h : i ∈ I) : U i ⊆ O := (filter_subset ..).trans (hB i h)
  have hs : a.Safe I U (b+4*J) := by
    intro i h q hq he
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hc i h q hq he)
  have hclean (i) (_ : i ∈ I) (p) (hp : p ∈ U i) : Loose.Clean a.g i p := (mem_filter.mp hp).2
  obtain ⟨A⟩ := a.table hi ht (fun i h => (hU i h).trans ho)
    (fun i h => card_le_card (hU i h)) hs hclean L
  obtain ⟨w,hw,he⟩ := A.master p.hpos p.cap p.kpos
    (fun i h => a.row_sub ((hU _ h).trans ho) (hi _ h) p.lpos)
  have hgood := Loose.clean_count a.g hi hg (hr.le.trans hm) hB hb
  have hh := Scale.after_cuts p (by omega) hd hgood (a.lower ho hU hi p.lpos)
  have ha := Scale.after_removal p hh h₂ hw
  simp only [box,card_product,card_range] at he
  exact Scale.impossible p hr.pos (by omega) hm hd ha he

include a in
theorem fraction_of (h : ∀ I : Finset ℕ, (∀ i ∈ I, i+2 < S.card) →
    Set.InjOn (fun i => (a.shape i).t) ↑I → I.card = (S.card-2)/2 →
    ∃ z : Coeff, a.Popular I z ∧ 2*P.card ≤ 3*(locus P z).card) :
    ∃ z : Coeff, z ≠ 0 ∧ General (locus P z) ∧ S.card+1 ≤ 4*(locus S z).card ∧
      2*P.card ≤ 3*(locus P z).card := by
  let T := range (S.card-2)
  have ht : ∀ i ∈ T, i+2 < S.card := fun i hi => by have := mem_range.mp hi; omega
  obtain ⟨J,hJ,hh,hf⟩ := a.separated T ht
  let r := (S.card-2)/2
  have h₁ : r ≤ J.card := by unfold T at hh;rw [card_range] at hh;unfold r;omega
  obtain ⟨I,hI,hc⟩ := exists_subset_card_eq h₁
  obtain ⟨z,⟨hz,hg,hu⟩,hz'⟩ := h I (fun i h => ht i (hJ (hI h))) (hf.mono (coe_subset.mpr hI)) hc

  refine ⟨z,hz,hg,?_,hz'⟩
  let K := I \ a.avoid I z
  have hs' : K ⊆ range S.card := by
    intro i hi
    have := ht i (hJ (hI (mem_sdiff.mp hi).1))
    exact mem_range.mpr (by omega)
  have hsub : K.image a.g.v ⊆ locus S z := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨a.g.mem i (mem_range.mp (hs' hi)),?_⟩
    exact not_not.mp fun hn => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hn⟩)
  have h₁ := card_le_card hsub
  rw [card_image_of_injOn (a.g.inject.mono (coe_subset.mpr hs'))] at h₁
  have h₂ : K.card+(a.avoid I z).card = I.card := card_sdiff_add_card_eq_card (filter_subset ..)
  unfold r at hc
  omega

include a in
theorem fraction (hD : 0 < D) (hn : 0 < P.card) (hs : S.card+1 ≤ P.card)
    (hl : 7*10^29*D^9*P.card^5 ≤ (S.card+1)^7)
    (hd : R.card ≤ 2*D*P.card) :
    ∃ z : Coeff, z ≠ 0 ∧ General (locus P z) ∧ S.card+1 ≤ 4*(locus S z).card ∧
      2*P.card ≤ 3*(locus P z).card := by
  apply a.fraction_of
  intro I hi ht h
  exact a.concentrated hi ht
    (Scale.length hD hn hs hl (by rw [h];omega) (by rw [h];omega)) hd

end Scene


theorem lift_fraction (hm : (Third.crossCodes V P).card ≤ 2*D*P.card)
    (hv : ∀ x ∈ V, Vertex V x) (hh : 20 ≤ V.card)
    (h : ∀ {S T : Finset ℂ} {R : Finset ℝ}, Scene S T R →
      S.card+1 = V.card → T.card = P.card → R.card ≤ 2*D*T.card →
      ∃ z : Coeff, z ≠ 0 ∧ General (locus T z) ∧ S.card+1 ≤ 4*(locus S z).card ∧
        2*T.card ≤ 3*(locus T z).card) :
    ∃ A ⊆ P, ∃ W ⊆ V, General (A ∪ W) ∧ OnConic (A ∪ W) ∧ V.card ≤ 4*W.card ∧
      2*P.card ≤ 3*A.card := by
  obtain ⟨F,hF⟩ := shear_separates (V ∪ P)
  rw [image_union] at hF
  have hv' : ∀ x ∈ V.image F, Vertex (V.image F) x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hv y hy).image_affine F
  have he := card_image_of_injective P F.injective
  have he' := card_image_of_injective V F.injective
  obtain ⟨S,hS,hcard,⟨g⟩⟩ := polygon ((Third.convex_general hv).image_affine F) hv'
    (hF.mono (coe_subset.mpr subset_union_left)) (by omega)
  obtain ⟨u⟩ := Third.board g hS hF
  let a : Scene S (P.image F) _ := ⟨u,hF.mono (coe_subset.mpr subset_union_right)⟩
  obtain ⟨q,hq,_,hw,hu⟩ := h a (hcard.trans he') he
    (card_image_le.trans (by rwa [Third.affine_cross,he]))
  let A := locus (P.image F) q
  let W := locus S q
  have hA : A ⊆ P.image F := locus_subset ..
  have hW : W ⊆ V.image F := (locus_subset ..).trans hS
  have hz : ∀ x ∈ A ∪ W, eval x q = 0 := fun x hx =>
    (mem_union.mp hx).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  have hg : General (A ∪ W) := by
    by_contra hg
    have h := Loose.four (hF.mono (coe_subset.mpr (union_subset
      (hA.trans subset_union_right) (hW.trans subset_union_left)))) hz hq hg
      (g.gen.mono (locus_subset S q)) (fun _ hx => (mem_filter.mp hx).2)
    omega
  refine ⟨A.image F.symm,?_,W.image F.symm,?_,?_,?_,?_,?_⟩
  · simpa only [image_affine_symm] using image_mono F.symm hA
  · simpa only [image_affine_symm] using image_mono F.symm hW
  · rw [←image_union]
    exact hg.image_affine F.symm
  · rw [←image_union]
    exact (on_conic.mpr ⟨q,hq,hz⟩).image_affine F.symm
  · rwa [card_image_of_injective _ F.symm.injective,←he',←hcard]
  rwa [card_image_of_injective _ F.symm.injective,←he]

/-- Only cross-directions are counted. Neither inclusion nor general position
of the second set is required. -/
theorem two_thirds_cross (hD : 0 < D) (hn : 0 < P.card)
    (hm : (Third.crossCodes V P).card ≤ 2*D*P.card)
    (hs : V.card ≤ P.card) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 7*10^29*D^9*P.card^5 ≤ V.card^7) :
    ∃ A ⊆ P, ∃ W ⊆ V, General (A ∪ W) ∧ OnConic (A ∪ W) ∧ V.card ≤ 4*W.card ∧
      2*P.card ≤ 3*A.card := by
  have hh : 20 ≤ V.card := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left (show V.card ≤ 20 by omega) 7
    have h₂ := Nat.one_le_iff_ne_zero.mpr (by positivity : D^9*P.card^5 ≠ 0)
    linarith only [hl,h₁,h₂]
  apply lift_fraction hm hv hh
  intro S T R a hs' ht hd
  exact a.fraction hD (by rwa [ht]) (by rwa [hs',ht]) (by rwa [hs',ht]) hd

theorem two_thirds_linear (hD : 0 < D) (hn : 0 < P.card) (hm : (lines P).card ≤ 2*D*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 7*10^29*D^9*P.card^5 ≤ V.card^7) :
    ∃ A ⊆ P, OnConic A ∧ 2*P.card ≤ 3*A.card := by
  obtain ⟨A,hA,W,_,hg,h,_,ha⟩ := two_thirds_cross hD hn
    ((Third.cross_le hs (Subset.refl _)).trans hm) (card_le_card hs) hv hl
  obtain ⟨q,hq,he⟩ := on_conic.mp h
  exact ⟨A,hA,on_conic.mpr ⟨q,hq,fun _ hx => he _ (mem_union_left _ hx)⟩,ha⟩

theorem two_thirds (hn : 0 < P.card) (hm : (lines P).card ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (hl : 7*10^29*P.card^5 ≤ V.card^7) :
    ∃ A ⊆ P, OnConic A ∧ 2*P.card ≤ 3*A.card :=
  two_thirds_linear (by decide : 0 < 1) hn (by simpa using hm) hs hv (by simpa using hl)

end Views

end Directions
