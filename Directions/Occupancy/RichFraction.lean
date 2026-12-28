module

public import Directions.Occupancy.RichPower

/-!
# Transferring the numerical estimate to convex chains
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {C o V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich

namespace Input
variable (g' : Input s α β c)
include g'

theorem concentrated (hi : ∀ i ∈ I, i+2 < S.card)
    (ht : Set.InjOn (fun i => (a.shape i).t) ↑I)
    (hr : Range s α β c C P.card I.card) (hd : D.card ≤ 2*C*P.card) :
    ∃ z : Coeff, a.Popular I z ∧ 2*P.card ≤ 3*(locus P z).card := by
  by_contra! hu
  have hg : 10^13 ≤ I.card := le_trans (by decide) hr.big
  obtain ⟨O,ho,hO,hf⟩ := a.control (b := (P.card+2)/3) hi (by omega) (by omega)
    (fun q hq => by have := hu q hq;omega)
  have hm : P.card ≤ 3*O.card := by omega
  obtain ⟨J,H,K,L,p⟩ := hr.parameters
  let b := O.card/J+1
  obtain ⟨h₁,h₂⟩ := p.toCuts.split hm (b := b) rfl
  obtain ⟨B,hB,hc,hb⟩ := a.protect hi (by omega) ho hf h₁
  let U := Loose.cleaned a.g B
  have hU (i) (h : i ∈ I) : U i ⊆ O := (filter_subset ..).trans (hB i h)
  have hs : a.Safe I U (b+4*J) := by
    intro i h q hq he
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hc i h q hq he)
  have hclean (i) (_ : i ∈ I) (p) (hp : p ∈ U i) : Loose.Clean a.g i p := (mem_filter.mp hp).2
  have hz := hr.selection p (card_le_card ho) h₂
  obtain ⟨w,hw,he⟩ := sweep a ho hi ht hU hclean hs g'.bound hz p.lpos
  have hgood := Loose.clean_count a.g hi hg (hr.le.trans hm) hB hb
  have hh := p.toCuts.after_cuts (by omega) hd hgood (a.lower ho hU hi p.lpos)
  have ha := p.toCuts.after_removal hh h₂ hw
  exact hr.impossible p hm hd ha he

include a in
theorem fraction (hD : 0 < C) (hn : 0 < P.card) (hs : S.card+1 ≤ P.card)
    (hl : wide s α β c C P.card (S.card+1))
    (hd : D.card ≤ 2*C*P.card) :
    ∃ z : Coeff, z ≠ 0 ∧ General (locus P z) ∧ S.card+1 ≤ 4*(locus S z).card ∧
      2*P.card ≤ 3*(locus P z).card := by
  apply a.fraction_of
  intro I hi ht h
  exact concentrated g' (a:=a) hi ht
    (g'.enough hD hn (by rw [h];omega) (by have := g'.length hD hn hl; rw [h];omega) hl) hd


variable {U' : Finset ℂ}

theorem cross (hD : 0 < C) (hn : 0 < P.card)
    (hm : (Third.crossCodes U' P).card ≤ 2*C*P.card)
    (hs : U'.card ≤ P.card) (hv : ∀ x ∈ U', Vertex U' x)
    (hl : wide s α β c C P.card U'.card) :
    ∃ A ⊆ P, ∃ W ⊆ U', General (A ∪ W) ∧ OnConic (A ∪ W) ∧ U'.card ≤ 4*W.card ∧
      2*P.card ≤ 3*A.card := by
  have hh : 20 ≤ U'.card := le_trans (by decide) (g'.length hD hn hl)
  apply lift_fraction hm hv hh
  intro S T R a hs' ht hd
  exact fraction g' (a:=a) hD (by rwa [ht]) (by rwa [hs',ht]) (by rwa [hs',ht]) hd

theorem majority_subset (hD : 0 < C) (hn : 0 < P.card) (hm : (lines P).card ≤ 2*C*P.card)
    (hs : U' ⊆ P) (hv : ∀ x ∈ U', Vertex U' x)
    (hl : wide s α β c C P.card U'.card) :
    ∃ A ⊆ P, OnConic A ∧ 2*P.card ≤ 3*A.card := by
  obtain ⟨A,hA,W,_,hg,h,_,ha⟩ := cross g' hD hn
    ((Third.cross_le hs (Subset.refl _)).trans hm) (card_le_card hs) hv hl
  obtain ⟨q,hq,he⟩ := on_conic.mp h
  exact ⟨A,hA,on_conic.mpr ⟨q,hq,fun _ hx => he _ (mem_union_left _ hx)⟩,ha⟩

end Input

end Rich

end Views

end Directions
