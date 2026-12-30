/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryEdge

/-!
# Equality sets are wheels with at most one deletion
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

variable {P A : Finset ℂ} {h B : ℕ} {p : ℂ}

structure Near (P : Finset ℂ) (h : ℕ) (p : ℂ) : Prop extends Valid h p where
  sub : P ⊆ points h p
  enough : h+2 ≤ P.card

namespace Shape
variable (v : Shape P A h p)
include v

theorem axis_at_edge (hb : LineBound P B) (he : Edge P B) : code p ∈ roots h := by
  obtain ⟨hn,ht⟩ := v.full_size hb he
  have hi := v.two he
  have ho := v.even hi
  have hf := v.target_seen
  rw [ht] at hf
  by_contra hno
  have hd (x) (hx : x ∈ roots h) : x^2 ≠ code p := by
    intro he
    apply hno
    rw [← he,sq]
    exact mul_mem_roots v.pos hx hx
  have hl : (ends h p).card ≤ 12 := by
    apply nondiameter v.pos v.nz v.off
    intro x hx h
    have hx' := (mem_filter.mp hx).1
    exact hd x hx' ((Fu.diameter_iff (roots_unit v.pos hx') v.nz v.off).mp h)
  have hu : insert (code p) (codes A) ⊆ codes P :=
    insert_subset (v.axis_mem hi) (codes_mono v.main.sub)
  have h₁ := fan_budget v.pos v.off (Subset.refl _) hf hu (by
    intro x hx h
    rcases mem_insert.mp h with h|h
    · exact (hd x hx (axis_vertex v.nz (roots_unit v.pos hx) v.off h)).elim
    rw [v.regular.dirs] at h
    exact mem_filter.mpr ⟨hx,partner_mem v.pos hx h⟩)
  rw [card_insert_of_notMem (by rwa [Trim.old v.pos ho v.regular]),
    v.regular.card v.pos,card_roots v.pos] at h₁
  unfold Edge threshold at he
  split_ifs at he <;> omega

theorem near (hb : LineBound P B) (he : Edge P B) (hn : 11 ≤ P.card) : Near P h p := by
  have hs := (v.full_size hb he).1
  refine ⟨⟨by omega,v.even (v.two he),v.nz,v.off,v.axis_at_edge hb he⟩,?_,by omega⟩
  intro x hx
  rw [Wheel.mem]
  by_cases h : x = 0
  · exact Or.inl h
  by_cases ha : x ∈ A
  · exact Or.inr (Or.inr (Or.inr (v.regular.sub ha)))
  have ht := v.main.count
  have he' : symmetry x = symmetry p := card_le_one.mp (show
      (((P \ A).erase 0).image symmetry).card ≤ 1 by omega)
    _ (mem_image_of_mem _ (mem_erase.mpr ⟨h,mem_sdiff.mpr ⟨hx,ha⟩⟩))
    _ (mem_image_of_mem _ v.pole)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with e|e
  · exact Or.inr (Or.inr (Or.inl e))
  exact Or.inr (Or.inl e)
end Shape

namespace Near
variable (v : Near P h p)
include v

theorem missing : (points h p \ P).card ≤ 1 := by
  have := card_sdiff_add_card_eq_card v.sub
  have := v.enough
  have := v.size
  omega

theorem size_eq : P.card = h+2+P.card%2 := by
  have := v.enough
  have := v.size
  have := card_le_card v.sub
  have := Nat.even_iff.mp v.even
  omega

theorem old : roots h ⊆ codes P := by
  have ho : OneLayer (P ∩ roots h) h := by
    apply OneLayer.of_dense v.pos inter_subset_right
    have hs : roots h \ P ⊆ points h p \ P := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem.mpr (Or.inr (Or.inr (Or.inr hx))),hn⟩
    have := (card_le_card hs).trans v.missing
    have hh := card_sdiff_add_card_inter (roots h) P
    rw [card_roots v.pos,inter_comm] at hh
    have := v.big
    omega
  conv_lhs => rw [← Trim.old v.pos v.even ho]
  exact codes_mono inter_subset_left

theorem fan_mem (x : ℂ) (hx : x ∈ roots h) : fan p x ∈ codes P := by
  have hu := v.unit _ hx
  have hn : x ≠ p := fun e => v.off (e ▸ hu)
  by_cases ht : x ∈ P ∧ p ∈ P
  · exact code_sub_mem ht.1 ht.2 hn
  have hs (y) (hy : y ∈ points h p) (hne : y ≠ x) (hnp : y ≠ p) : y ∈ P := by
    by_contra hyv
    have ha (z) (hz : z ∈ points h p) (hzy : y ≠ z) : z ∈ P := by
      by_contra hb
      exact hzy (card_le_one.mp v.missing _ (mem_sdiff.mpr ⟨hy,hyv⟩) _ (mem_sdiff.mpr ⟨hz,hb⟩))
    exact ht ⟨ha x (mem.mpr (Or.inr (Or.inr (Or.inr hx)))) hne,
      ha p (mem.mpr (Or.inr (Or.inr (Or.inl rfl)))) hnp⟩
  have ha := hs (-x) (mem.mpr (Or.inr (Or.inr (Or.inr (Moving.neg_root v.pos v.even hx)))))
    (fun e => unit_ne hu (neg_eq_self.mp e))
    (fun e => v.off (by rw [← e,norm_neg,hu]))
  have hb := hs (-p) (mem.mpr (Or.inr (Or.inl rfl)))
    (fun e => v.off (by rw [← norm_neg,e,hu])) (fun e => v.nz (neg_eq_self.mp e))
  have hc := code_sub_mem ha hb (neg_injective.ne hn)
  rw [show -x - -p = -(x-p) by ring,code_neg] at hc
  exact hc

theorem codes_eq : codes P = codes (points h p) := by
  refine Subset.antisymm (codes_mono v.sub) ?_
  rw [v.toValid.codes_eq]
  refine union_subset v.old (image_subset_iff.mpr ?_)
  exact fun x hx => v.fan_mem x (mem_sdiff.mp hx).1

theorem count : (codes P).card + (ends h p).card = 2*h := by
  rw [v.codes_eq,← card_lines]
  exact v.toValid.count

theorem nonellipse : ¬ EllipseOrCentre P := by
  rintro ⟨F,hF⟩
  let T := P.erase (F.symm 0)
  have hu : ∀ z ∈ T.image F, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    exact (hF x hx).resolve_left (fun e => hn (F.injective (e.trans (F.apply_symm_apply _).symm)))
  have he := (CapSharp.circle hu).image_affine F.symm
  rw [image_affine_symm] at he
  have hb := v.largest ((erase_subset ..).trans v.sub) he
  rw [card_erase_eq_ite] at hb
  have := v.enough
  split at hb <;> omega

theorem edge_iff : Edge P B ↔ (ends h p).card = if 4+P.card%2 ≤ B then 14 else 12 := by
  have := v.size_eq
  have := v.count
  unfold Edge threshold
  split_ifs <;> omega

end Near


end Wheel

end Directions.BandGap.Lift

