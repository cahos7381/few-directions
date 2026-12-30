/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowConic

/-!
# Extending either part of the rectangle to fill the sampled interval
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

theorem incompatible (hf : Full P X) (hg : General X) (ha : A ⊆ P) (hc : OnConic A)
    (hy : Y ⊆ X) (hs : 5 ≤ (Y ∩ A).card) (h₀ : Disjoint U X)
    (h₁ : 5 ≤ (U ∩ A).card) : False := by
  have hx := absorb hf hg ha hc (hs.trans (card_le_card (fun _ ht =>
    mem_inter.mpr ⟨(mem_inter.mp ht).2,hy (mem_inter.mp ht).1⟩)))
  obtain ⟨x,hx'⟩ := card_pos.mp (lt_of_lt_of_le (by decide) h₁)
  exact disjoint_left.mp h₀ (mem_inter.mp hx').1 (hx (mem_inter.mp hx').2)

theorem Team.ahead (h : Team P i (i+D*s) U V) (hp : Clean P) (hb : LineBound P B)
    (hf : Full P X) (hg : General X) (hu : U.Nonempty) (hv : s ≤ (V ∩ X).card)
    (hs : crossThreshold B D ≤ s) (he : crossFactor B D*5 ≤ s) :
    (Wiring.Sectors.ahead P V i (i+D*s) \ X).card < s := by
  by_contra! hl
  obtain ⟨A,ha,ha'⟩ := exists_subset_card_eq hl
  obtain ⟨Y,hy,hy'⟩ := exists_subset_card_eq hv
  have ha₀ := (ha.trans sdiff_subset).trans (filter_subset ..)
  have hy₀ := hy.trans inter_subset_left
  obtain ⟨Z,hz,_,hc,h₁,h₂⟩ := still_conic hp.sep hb ha₀ (hy₀.trans h.right) ha' hy'
    (fun _ ha _ hb => h.still_right hu _ (hy₀ ha) _ (hy₀ hb))
    (fun _ ht _ hx => (mem_filter.mp (mem_sdiff.mp (ha ht)).1).2 _ (hy₀ hx)) hs
  exact incompatible hf hg (hz.trans (union_subset ha₀ (hy₀.trans h.right))) hc
    (hy.trans inter_subset_right) (force_part (crossFactor_pos _ _) he h₂)
    (disjoint_left.mpr (fun _ ht => (mem_sdiff.mp (ha ht)).2))
    (force_part (crossFactor_pos _ _) he h₁)

theorem Team.behind (h : Team P i (i+D*s) U V) (hp : Clean P) (hb : LineBound P B)
    (hf : Full P X) (hg : General X) (hv : V.Nonempty) (hu : s ≤ (U ∩ X).card)
    (hs : crossThreshold B D ≤ s) (he : crossFactor B D*5 ≤ s) :
    (Wiring.Sectors.behind P U i (i+D*s) \ X).card < s := by
  by_contra! hl
  obtain ⟨A,ha,ha'⟩ := exists_subset_card_eq hl
  obtain ⟨Y,hy,hy'⟩ := exists_subset_card_eq hu
  have ha₀ := (ha.trans sdiff_subset).trans (filter_subset ..)
  have hy₀ := hy.trans inter_subset_left
  obtain ⟨Z,hz,_,hc,h₁,h₂⟩ := still_conic_rev hp.sep hb (hy₀.trans h.left) ha₀ hy' ha'
    (fun _ ha _ hb => h.still_left hv _ (hy₀ ha) _ (hy₀ hb))
    (fun _ hx _ ht => (mem_filter.mp (mem_sdiff.mp (ha ht)).1).2 _ (hy₀ hx)) hs
  exact incompatible hf hg (hz.trans (union_subset (hy₀.trans h.left) ha₀)) hc
    (hy.trans inter_subset_right) (force_part (crossFactor_pos _ _) he h₁)
    (disjoint_left.mpr (fun _ ht => (mem_sdiff.mp (ha ht)).2))
    (force_part (crossFactor_pos _ _) he h₂)

theorem Team.fill (h : Team P i (i+D*r) U V) (hp : Clean P) (hb : LineBound P B)
    (hu : U.card = r) (hv : V.card = r) (hr : crossThreshold B D ≤ r)
    (he : crossFactor B D*s ≤ r) (hs : 2*B < s) (hw : D*r = K*s)
    (ha : crossThreshold B K ≤ s) (hh : crossFactor B K*5 ≤ s) :
    ∃ X, Full P X ∧ General X ∧ (hull P U V i (i+D*r) \ X).card ≤ 2*s := by
  obtain ⟨X,hX,hg,h₁,h₂⟩ := h.conic hp hb hu hv hr he hs
  refine ⟨X,hX,hg,?_⟩
  have hpos := (crossThreshold_pos _ _).trans_le hr
  have hU : U.Nonempty := card_pos.mp (hu.symm ▸ hpos)
  have hV : V.Nonempty := card_pos.mp (hv.symm ▸ hpos)
  rw [hw] at h ⊢
  rw [hull,union_sdiff_distrib,two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add
    (h.ahead hp hb hX hg hU h₂ ha hh).le (h.behind hp hb hX hg hV h₁ ha hh).le)

end Directions.BandGap.Lift.SpanCount
