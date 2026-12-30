module

public import Addenda.Asymptotics.Power28Advance

/-!
# A separated subfamily covering a fixed fraction of any weighted sample
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {ι : Type*} {D S : Finset ℂ} {v t u : ℝ} {L : ℕ} {d : ℂ}

theorem crowd (hS : S ⊆ D) (hv : 0 < v) (hu : v ≤ u)
    (hsep : BandGap.Apart S v)
    (hreg : ∀ d ∈ S, (node D (4*u) d).card ≤ L*(node D v d).card)
    (hd : d ∈ S) :
    (node S (2*u) d).card ≤ L^2 := by
  let A := node S (2*u) d
  have hA : A ⊆ S := filter_subset _ _
  have hcap : caps D A v ⊆ node D (4*u) d := by
    intro p hp
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hep⟩ := mem_node.mp hp
    exact mem_node.mpr ⟨hp,(dist_triangle _ e _).trans (by linarith [(mem_node.mp he).2])⟩
  have hs : ∑ e ∈ A, (node D v e).card ≤ L*(node D v d).card := by
    rw [← card_biUnion (nodes_disjoint D (hsep.mono hA) le_rfl)]
    exact (card_le_card hcap).trans (hreg d hd)
  have hh (e) (he : e ∈ A) : (node D v d).card ≤ L*(node D v e).card := by
    apply le_trans _ (hreg _ (hA he))
    apply card_le_card
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_node.mp hp
    refine mem_node.mpr ⟨hp,(dist_triangle _ d _).trans ?_⟩
    rw [dist_comm e]
    linarith [(mem_node.mp he).2]
  have hpos : 0 < (node D v d).card :=
    card_pos.mpr ⟨d,mem_node.mpr ⟨hS hd,by rw [dist_self]; positivity⟩⟩
  have h := sum_le_sum hh
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  exact Nat.le_of_mul_le_mul_right ((h.trans (Nat.mul_le_mul_left _ hs)).trans_eq (by ring)) hpos

def assigned (E : Finset ι) (f : ι → ℂ) (t : ℝ) (d : ℂ) :=
  E.filter fun x => dist d (f x) ≤ t

theorem weighted [DecidableEq ι] (E : Finset ι) (f : ι → ℂ) (he : E.image f ⊆ D)
    (hv : 0 < v) (ht : 2*v ≤ t) (hu : t ≤ u)
    (hreg : ∀ d ∈ E.image f, (node D (4*u) d).card ≤ L*(node D v d).card) :
    ∃ T ⊆ E.image f, BandGap.Apart T u ∧
      E.card ≤ L^2*(T.biUnion (assigned E f t)).card := by
  obtain ⟨S,hS,hs,hc⟩ := net (E.image f) hv.le
  let w := fun d => (assigned E f t d).card
  have hdeg (d) (hd : d ∈ S) : (node S (2*u) d).card ≤ L^2 :=
    crowd (hS.trans he) hv (by linarith) hs (fun d hd => hreg d (hS hd)) hd
  obtain ⟨T,hT,hsep,hweight⟩ := greed w (show 0 < u by linarith) hdeg
  have hsub : E ⊆ S.biUnion (assigned E f t) := by
    intro x hx
    obtain ⟨d,hd,hh⟩ := hc _ (mem_image_of_mem f hx)
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hx,hh.trans ht⟩⟩
  have hdis : (T : Set ℂ).PairwiseDisjoint (assigned E f t) := by
    intro a ha b hb hne
    apply disjoint_left.mpr
    intro e he' hb'
    obtain ⟨he',he₁⟩ := mem_filter.mp he'
    have hm := he (mem_image_of_mem f he')
    exact disjoint_left.mp (nodes_disjoint D hsep hu ha hb hne)
      (mem_node.mpr ⟨hm,he₁⟩) (mem_node.mpr ⟨hm,(mem_filter.mp hb').2⟩)
  refine ⟨T,hT.trans hS,hsep,?_⟩
  rw [card_biUnion hdis]
  exact ((card_le_card hsub).trans card_biUnion_le).trans hweight

end Directions.BandGap.Escape28.Power28

