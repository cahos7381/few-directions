/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemOrder
public import Odd31.Segments.SystemMissing

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Compatibility on distinct supporting lines and order-type transport of partial systems. -/

namespace System

variable {P Q : Finset ℂ} {S : Finset Edge} {e f : Edge} {z : ℂ} {m : ℕ}

/-- The literal closed-segment formulation of primitivity. -/
def PrimitiveClosed (P : Finset ℂ) (e : Edge) : Prop :=
  e.1 ≠ e.2 ∧ (P : Set ℂ) ∩ _root_.segment ℝ e.1 e.2 = {e.1,e.2}

/-- Segments on distinct lines, with at least one hitting the line of the other. -/
def NonAvoiding (e f : Edge) : Prop :=
  line[ℝ,e.1,e.2] ≠ line[ℝ,f.1,f.2] ∧
    ((_root_.segment ℝ f.1 f.2 ∩ (line[ℝ,e.1,e.2] : Set ℂ)).Nonempty ∨
     (_root_.segment ℝ e.1 e.2 ∩ (line[ℝ,f.1,f.2] : Set ℂ)).Nonempty)

theorem primitive_closed_iff : PrimitiveClosed P e ↔ Primitive P e := by
  constructor
  · rintro ⟨hn,he⟩
    have ha : e.1 ∈ (P : Set ℂ) ∩ _root_.segment ℝ e.1 e.2 := by rw [he];simp
    have hb : e.2 ∈ (P : Set ℂ) ∩ _root_.segment ℝ e.1 e.2 := by rw [he];simp
    refine ⟨ha.1,hb.1,hn,?_⟩
    intro z hz h
    have ht : z ∈ ({e.1,e.2} : Set ℂ) := he ▸ ⟨hz,openSegment_subset_segment ℝ _ _ h⟩
    rw [openSegment_eq_image'] at h
    obtain ⟨t,⟨ht₁,ht₂⟩,rfl⟩ := h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    have hi := smul_left_injective ℝ (sub_ne_zero.mpr hn.symm)
    rcases ht with ht|ht
    · exact ht₁.ne' (hi (by simpa only [zero_smul] using (add_eq_left.mp ht)))
    exact ht₂.ne (hi (by
      simp only [one_smul]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht)))
  rintro ⟨ha,hb,hn,h⟩
  refine ⟨hn,?_⟩
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz,ht⟩
    rw [segment_eq_image'] at ht
    obtain ⟨t,⟨ht₁,ht₂⟩,rfl⟩ := ht
    rcases ht₁.eq_or_lt with rfl|ht₁
    · exact Or.inl (by simp)
    rcases ht₂.eq_or_lt with rfl|ht₂
    · exact Or.inr (by simp)
    apply (h _ hz _).elim
    rw [openSegment_eq_image']
    exact ⟨_,⟨ht₁,ht₂⟩,rfl⟩
  rintro (rfl|rfl)
  · exact ⟨ha,left_mem_segment ..⟩
  exact ⟨hb,right_mem_segment ..⟩

theorem line_iff_turn (he : e.1 ≠ e.2) :
    z ∈ line[ℝ,e.1,e.2] ↔ turn e.1 e.2 z = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    rw [turn,AffineMap.lineMap_apply_module',add_sub_cancel_right,det_smul_right,det_self,mul_zero]
  intro ht
  rcases eq_or_ne z e.1 with rfl|hz
  · exact ⟨0,by simp⟩
  have hu := sub_ne_zero.mpr he.symm
  have hv := sub_ne_zero.mpr hz
  obtain ⟨t,hh⟩ := (code_eq_iff hv hu).mp ((code_eq_iff_det hu hv).mpr ht).symm
  exact ⟨t,by rw [AffineMap.lineMap_apply_module',hh,sub_add_cancel]⟩

theorem line_hit_iff (he : e.1 ≠ e.2) :
    Meets e f ↔ (_root_.segment ℝ f.1 f.2 ∩ (line[ℝ,e.1,e.2] : Set ℂ)).Nonempty := by
  simp only [Meets,Set.nonempty_def,Set.mem_inter_iff,AffineSubspace.mem_coe,line_iff_turn he]

theorem Meets.equal_lines (h : Meets e f) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hh : color e = color f) : line[ℝ,e.1,e.2] = line[ℝ,f.1,f.2] := by
  have hs := meets_iff.mp h
  have hu := (collinear_color he hf).mp hh
  rw [hu] at hs
  have hz : turn e.1 e.2 f.2 = 0 := by nlinarith
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
    ((line_iff_turn he).mpr (hu.trans hz)) ((line_iff_turn he).mpr hz) hf).symm

theorem nonAvoiding_iff (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) : NonAvoiding e f ↔ Distinct e f := by
  rw [NonAvoiding,←line_hit_iff he,←line_hit_iff hf]
  constructor
  · rintro ⟨hn,hh⟩
    refine ⟨fun ht => hn ?_,hh⟩
    rcases hh with h|h
    · exact h.equal_lines he hf ht
    exact (h.equal_lines hf he ht.symm).symm
  rintro ⟨hn,hh⟩
  refine ⟨fun ht => hn ?_,hh⟩
  apply (collinear_color he hf).mpr
  have ha : f.1 ∈ line[ℝ,e.1,e.2] := by rw [ht];exact left_mem_affineSpan_pair ..
  have hb : f.2 ∈ line[ℝ,e.1,e.2] := by rw [ht];exact right_mem_affineSpan_pair ..
  exact ((line_iff_turn he).mp ha).trans ((line_iff_turn he).mp hb).symm

theorem partial_iff : Partial P S ↔
    (∀ e ∈ S, PrimitiveClosed P e) ∧ (S : Set Edge).Pairwise NonAvoiding := by
  simp only [primitive_closed_iff]
  constructor
  · intro h
    refine ⟨h.primitive,?_⟩
    intro e he f hf hn
    apply (nonAvoiding_iff (h.primitive _ he).2.2.1 (h.primitive _ hf).2.2.1).mpr
    exact ⟨fun hh => hn (h.injective he hf hh),h.compatible _ he _ hf⟩
  rintro ⟨hp,hn⟩
  have hd (e f : Edge) (he : e ∈ S) (hf : f ∈ S) (hh : e ≠ f) : Distinct e f :=
    (nonAvoiding_iff (hp _ he).2.2.1 (hp _ hf).2.2.1).mp (hn he hf hh)
  refine ⟨hp,?_,?_⟩
  · intro e he f hf
    rcases eq_or_ne e f with rfl|hh
    · exact Compatible.refl _
    exact (hd _ _ he hf hh).2
  intro e he f hf hh
  exact by_contra fun ht => (hd _ _ he hf ht).1 hh

theorem hasSize_iff : HasSize P m ↔ ∃ S : Finset Edge, S.card = m ∧
    (∀ e ∈ S, PrimitiveClosed P e) ∧ (S : Set Edge).Pairwise NonAvoiding := by
  simp only [HasSize,partial_iff,and_comm (b := _ = m)]

variable {g : ℂ → ℂ}

theorem Oriented.transport_partial (h : Oriented P Q g) (hp : Critical P)
    (hs : HasSize P m) : HasSize Q m := by
  obtain ⟨S,hs,rfl⟩ := hs
  have hl : S.toList.Pairwise Distinct := by
    apply S.nodup_toList.pairwise_of_forall_ne
    intro a ha b hb hn
    rw [mem_toList] at ha hb
    exact ⟨fun hh => hn (hs.injective ha hb hh),hs.compatible _ ha _ hb⟩
  have hl₁ : S.card = (S.toList.map (push g)).length := by rw [List.length_map,length_toList]
  rw [hl₁]
  apply HasSize.of_list
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact h.primitive hp (hs.primitive _ (mem_toList.mp ha))
  apply List.pairwise_map.mpr
  exact hl.imp_of_mem fun ha hb => h.distinct hp
      (hs.primitive _ (mem_toList.mp ha)) (hs.primitive _ (mem_toList.mp hb))

end System

open Directions.Critical.System

theorem SameOrder.hasSize_iff {P Q : Finset ℂ} {m : ℕ} (h : SameOrder P Q)
    (hp : Critical P) (hq : Critical Q) : HasSize P m ↔ HasSize Q m := by
  obtain ⟨_,hf⟩ := oriented_of_same h
  obtain ⟨_,hg⟩ := oriented_of_same h.symm
  exact ⟨hf.transport_partial hp,hg.transport_partial hq⟩

theorem SameOrder.optimal_iff {P Q : Finset ℂ} {m : ℕ} (h : SameOrder P Q)
    (hp : Critical P) (hq : Critical Q) : Optimal P m ↔ Optimal Q m := by
  simp only [Optimal,h.hasSize_iff hp hq]

end Directions.Critical
