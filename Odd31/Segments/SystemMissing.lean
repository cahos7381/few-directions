/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemPartial
public import Odd31.Segments.SystemModel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Lower bounds by explicit partial systems and upper bounds by missing directions. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {x y z : ℂ} {d : ℕ} {p q u v : V} {S : List V}

variable {a e f : Stroke} {A U R : List Stroke} {B : Finset Edge}

theorem HasSize.of_list {L : List Edge} (hp : ∀ e ∈ L, Primitive P e)
    (hx : L.Pairwise Distinct) :
    HasSize P L.length := by
  have : Std.Symm Distinct :=
    ⟨fun _ _ h => ⟨Ne.symm h.1,Compatible.symm h.2⟩⟩
  have ht (a b : Edge) (ha : a ∈ L.toFinset) (hb : b ∈ L.toFinset) (hn : a ≠ b) :
      Distinct a b := hx.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hn
  have hn : (L.map color).Nodup := List.pairwise_map.mpr (hx.imp fun h => h.1)
  refine ⟨L.toFinset,⟨fun a ha => hp a (List.mem_toFinset.mp ha),?_,?_⟩,
    List.toFinset_card_of_nodup (hn.of_map _)⟩
  · intro a ha b hb
    rcases eq_or_ne a b with rfl|hh
    · exact Compatible.refl _
    exact (ht _ _ ha hb hh).2
  · intro a ha b hb hh
    exact by_contra fun hn => (ht _ _ ha hb hn).1 hh

theorem HasSize.witness (h : witness d S R = true) : HasSize (board d S) R.length := by
  simp only [System.witness,Bool.and_eq_true] at h
  rw [←List.length_map (f:=eval d)]
  refine HasSize.of_list ?_ (transverse_sound h.1.1 h.1.2 h.2)
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact (soundEdge_ok h.1.1 (List.all_eq_true.mp h.1.2 e he)).2

theorem HasSize.model {q : Spec} {L : List Index}
    (h : System.witness q.1 (vectors q) (strokes q L) = true) :
    HasSize (Atlas.model q) L.length := by
  simpa only [eq_model,strokes,List.length_map] using HasSize.witness h

theorem Seen.part_primitive (h : Seen d B e) (hc : Partial P B) : Primitive P (eval d e) := by
  rcases h with h|h
  · exact hc.primitive _ h
  exact (hc.primitive _ h).swap

theorem Seen.part_mem_compatible (h : Seen d B e) (hc : Partial P B)
    {b : Edge} (hb : b ∈ B) : Compatible (eval d e) b := by
  rcases h with h|h
  · exact hc.compatible _ h _ hb
  exact (hc.compatible _ h _ hb).swap

theorem Seen.part_compatible (h : Seen d B e) (hc : Partial P B)
    (k : Seen d B f) : Compatible (eval d e) (eval d f) := by
  rcases k with k|k
  · exact h.part_mem_compatible hc k
  exact (h.part_mem_compatible hc k).symm.swap.symm

theorem Partial.representative (hc : Partial (board d S) B) (hm : color (eval d a) ∈ B.image color) :
    ∃ e ∈ pairs S, Inside e S ∧ Seen d B e ∧ color (eval d e) = color (eval d a) := by
  obtain ⟨⟨x,y⟩,he,hh⟩ := mem_image.mp hm
  obtain ⟨hx,hy,hn,_⟩ := hc.primitive _ he
  change x ∈ board d S at hx
  change y ∈ board d S at hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have hm : p ≠ q := by rintro rfl;exact hn rfl
  rcases pairs_mem hp hq hm with h|h
  · exact ⟨_,h,⟨hp,hq⟩,Or.inl he,hh⟩
  exact ⟨_,h,⟨hq,hp⟩,Or.inr he,(color_swap (eval d (p,q))).trans hh⟩

theorem Partial.available (hc : Partial (board d S) B) (hs : S.all V.good = true)
    (ha : direction d S a = true) (hm : color (eval d a) ∈ B.image color) :
    ∃ e ∈ choices d S a, Good e ∧ Seen d B e := by
  rw [direction,Bool.and_eq_true,onBoard_iff] at ha
  have h₁ := ha.1.good hs
  have h₂ := h₁.ne ha.2
  obtain ⟨e,he,hi,hb,hh⟩ := hc.representative hm
  have hg := hi.good hs
  have hp := hb.part_primitive hc
  have hn := hp.2.2.1
  refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,hg,hb⟩
  rw [Bool.and_eq_true,clear_iff hi hs hn,Bool.not_eq_true',←Bool.not_eq_true]
  refine ⟨?_,hp⟩
  intro hz
  have hx := V.independent_sound hz
  rw [hg.vec_eval,h₁.vec_eval] at hx
  exact hx ((code_eq_iff_det (sub_ne_zero.mpr hn.symm) (sub_ne_zero.mpr h₂.symm)).mp hh)

theorem Partial.viable_of_system {R : List (List Stroke)} (hc : Partial P B)
    (hr : ∀ r ∈ R, ∃ e ∈ r, Good e ∧ Seen d B e)
    (hu : ∀ e ∈ U, Good e ∧ Seen d B e) :
    viable d R U = true := by
  induction R generalizing U with
  | nil => rfl
  | cons r R ih =>
    obtain ⟨e,he,hg,hb⟩ := hr _ List.mem_cons_self
    refine List.any_eq_true.mpr ⟨e,he,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · refine List.all_eq_true.mpr fun f hf => ?_
      obtain ⟨hg',hb'⟩ := hu _ hf
      exact (compat_iff hg hg').mpr (hb.part_compatible hc hb')
    refine ih (fun r' h => hr _ (List.mem_cons_of_mem _ h)) ?_
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact ⟨hg,hb⟩
    exact hu _ h

theorem Partial.missing (hc : Partial (board d S) B) (h : blocked d S A = true) :
    ∃ a ∈ A, color (eval d a) ∉ B.image color := by
  simp only [blocked,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true] at h
  by_contra! hm
  apply h.2
  refine hc.viable_of_system ?_ (by simp)
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact hc.available h.1.1 (List.all_eq_true.mp h.1.2 _ ha) (hm a ha)

end System


end Directions.Critical
