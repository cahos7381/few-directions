/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemOrderBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Transporting a complete system along an order-type isomorphism of critical configurations. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {g : ℂ → ℂ} {e f : Edge}

def push (g : ℂ → ℂ) (e : Edge) : Edge := (g e.1,g e.2)

theorem Oriented.primitive (h : Oriented P Q g) (hp : Critical P) (he : Primitive P e) :
    Primitive Q (push g e) := by
  obtain ⟨hx,hy,hn,hs⟩ := he
  refine ⟨h.2.1 ▸ mem_image_of_mem g hx,h.2.1 ▸ mem_image_of_mem g hy,
    fun hh => hn (h.1 hx hy hh),?_⟩
  intro z hz
  rw [←h.2.1] at hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact (h.between hp hx hy hw hn).not.mp (hs w hw)

theorem Oriented.contact (h : Oriented P Q g) (he : Primitive P e)
    (hf : Primitive P f) (h₁ : Meets e f) : Meets (push g e) (push g f) := by
  rw [meets_iff] at h₁ ⊢
  apply le_of_not_gt
  intro hon
  exact h₁.not_gt (signReal_pos.mp
    ((h.product he.1 he.2.1 hf.1 hf.2.1).trans (signReal_pos.mpr hon)))

theorem collinear_color (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    color e = color f ↔ turn e.1 e.2 f.1 = turn e.1 e.2 f.2 := by
  rw [color,color,code_eq_iff_det (sub_ne_zero.mpr he.symm) (sub_ne_zero.mpr hf.symm)]
  simp only [turn,det_sub_right]
  constructor <;> intro h <;> linarith

theorem Oriented.separate (h : Oriented P Q g) (hp : Critical P)
    (he : Primitive P e) (hf : Primitive P f)
    (hm : Meets e f) (hn : color e ≠ color f) :
    color (push g e) ≠ color (push g f) := by
  intro hh
  have he' := h.primitive hp he
  have hf' := h.primitive hp hf
  have hu := (collinear_color he'.2.2.1 hf'.2.2.1).mp hh
  have hs := meets_iff.mp (h.contact he hf hm)
  rw [hu] at hs
  have hz : turn (push g e).1 (push g e).2 (push g f).2 = 0 := by nlinarith
  apply hn
  rw [collinear_color he.2.2.1 hf.2.2.1]
  exact ((h.zero he.1 he.2.1 hf.1).mpr (hu.trans hz)).trans
    ((h.zero he.1 he.2.1 hf.2.1).mpr hz).symm

theorem Oriented.distinct (h : Oriented P Q g) (hp : Critical P)
    (he : Primitive P e) (hf : Primitive P f) (hd : Distinct e f) :
    Distinct (push g e) (push g f) := by
  rcases hd with ⟨hn,ht|ht⟩
  · exact ⟨h.separate hp he hf ht hn,Or.inl (h.contact he hf ht)⟩
  exact ⟨Ne.symm (h.separate hp hf he ht (Ne.symm hn)),Or.inr (h.contact hf he ht)⟩

theorem Oriented.transport_system (h : Oriented P Q g) (hp : Critical P) (hq : Critical Q)
    (hs : HasCompleteSystem P) : HasCompleteSystem Q := by
  obtain ⟨S,hs⟩ := hs
  have hl : S.toList.Pairwise Distinct := by
    apply S.nodup_toList.pairwise_of_forall_ne
    intro a ha b hb hn
    rw [mem_toList] at ha hb
    exact ⟨hs.distinct ha hb hn,hs.compatible _ ha _ hb⟩
  apply of_list (L:=S.toList.map (push g))
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact h.primitive hp (hs.primitive _ (mem_toList.mp ha))
  · apply List.pairwise_map.mpr
    exact hl.imp_of_mem fun ha hb => h.distinct hp
      (hs.primitive _ (mem_toList.mp ha)) (hs.primitive _ (mem_toList.mp hb))
  have he : P.card = Q.card := by rw [←h.2.1,card_image_of_injOn h.1]
  rw [List.length_map,length_toList,hs.card]
  have := hp.count_add_one
  have := hq.count_add_one
  omega

end System

/-- Direction numbers need not be invariant under order type. Here equality
of their values follows from criticality on both sides. -/
theorem SameOrder.hasCompleteSystem_iff {P Q : Finset ℂ} (h : SameOrder P Q)
    (hp : Critical P) (hq : Critical Q) : HasCompleteSystem P ↔ HasCompleteSystem Q := by
  obtain ⟨_,hf⟩ := System.oriented_of_same h
  obtain ⟨_,hg⟩ := System.oriented_of_same h.symm
  exact ⟨hf.transport_system hp hq,hg.transport_system hq hp⟩

end Directions.Critical
