module

public import Directions.Occupancy.TenthParams
public import Directions.Occupancy.LookFraction

/-!
# Two thirds of the observers from a convex set of order n^(7/10)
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

theorem concentrated_tenth (hi : ∀ i ∈ I, i+2 < S.card)
    (ht : Set.InjOn (fun i => (a.shape i).t) ↑I)
    (hr : Tenth.Range D P.card I.card) (hd : R.card ≤ 2*D*P.card) :
    ∃ z : Coeff, a.Popular I z ∧ 2*P.card ≤ 3*(locus P z).card := by
  by_contra! hu
  have hg : 10^13 ≤ I.card := le_trans (by decide) hr.big
  obtain ⟨O,ho,hO,hf⟩ := a.control (b := (P.card+2)/3) hi (by omega) (by omega)
    (fun q hq => by have := hu q hq;omega)
  have hm : P.card ≤ 3*O.card := by omega
  obtain ⟨J,H,K,L,p⟩ := Tenth.parameters hr
  let b := O.card/J+1
  obtain ⟨h₁,h₂⟩ := p.toCuts.split hm (b := b) rfl
  obtain ⟨B,hB,hc,hb⟩ := a.protect hi (by omega) ho hf h₁
  let U := Loose.cleaned a.g B
  have hU (i) (h : i ∈ I) : U i ⊆ O := (filter_subset ..).trans (hB i h)
  have hs : a.Safe I U (b+4*J) := by
    intro i h q hq he
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hc i h q hq he)
  have hclean (i) (_ : i ∈ I) (p) (hp : p ∈ U i) : Loose.Clean a.g i p := (mem_filter.mp hp).2
  have hz := Tenth.size hr p (card_le_card ho) h₂
  obtain ⟨w,hw,he⟩ := a.sweep ho hi ht hU hclean hs hz p.lpos
  have hgood := Loose.clean_count a.g hi hg (hr.le.trans hm) hB hb
  have hh := p.toCuts.after_cuts (by omega) hd hgood (a.lower ho hU hi p.lpos)
  have ha := p.toCuts.after_removal hh h₂ hw
  exact Tenth.impossible hr p hm hd ha he

include a in
theorem fraction_tenth (hD : 0 < D) (hn : 0 < P.card) (hs : S.card+1 ≤ P.card)
    (hl : 2*10^93*D^14*P.card^7 ≤ (S.card+1)^10)
    (hd : R.card ≤ 2*D*P.card) :
    ∃ z : Coeff, z ≠ 0 ∧ General (locus P z) ∧ S.card+1 ≤ 4*(locus S z).card ∧
      2*P.card ≤ 3*(locus P z).card := by
  apply a.fraction_of
  intro I hi ht h
  exact a.concentrated_tenth hi ht
    (Tenth.length hD hn hs hl (by rw [h];omega) (by rw [h];omega)) hd

end Scene


/-- Only cross-directions are counted. Neither inclusion nor general position
of the second set is required. -/
theorem two_thirds_cross_tenth (hD : 0 < D) (hn : 0 < P.card)
    (hm : (Third.crossCodes V P).card ≤ 2*D*P.card)
    (hs : V.card ≤ P.card) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 2*10^93*D^14*P.card^7 ≤ V.card^10) :
    ∃ A ⊆ P, ∃ W ⊆ V, General (A ∪ W) ∧ OnConic (A ∪ W) ∧ V.card ≤ 4*W.card ∧
      2*P.card ≤ 3*A.card := by
  have hh : 20 ≤ V.card := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left (show V.card ≤ 20 by omega) 10
    have h₂ := Nat.one_le_iff_ne_zero.mpr (by positivity : D^14*P.card^7 ≠ 0)
    linarith only [hl,h₁,h₂]
  apply lift_fraction hm hv hh
  intro S T R a hs' ht hd
  exact a.fraction_tenth hD (by rwa [ht]) (by rwa [hs',ht]) (by rwa [hs',ht]) hd

theorem two_thirds_linear_tenth (hD : 0 < D) (hn : 0 < P.card) (hm : (lines P).card ≤ 2*D*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 2*10^93*D^14*P.card^7 ≤ V.card^10) :
    ∃ A ⊆ P, OnConic A ∧ 2*P.card ≤ 3*A.card := by
  obtain ⟨A,hA,W,_,hg,h,_,ha⟩ := two_thirds_cross_tenth hD hn
    ((Third.cross_le hs (Subset.refl _)).trans hm) (card_le_card hs) hv hl
  obtain ⟨q,hq,he⟩ := on_conic.mp h
  exact ⟨A,hA,on_conic.mpr ⟨q,hq,fun _ hx => he _ (mem_union_left _ hx)⟩,ha⟩

end Views

end Directions
