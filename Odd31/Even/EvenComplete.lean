/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenDelete

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- Adding any point to an odd critical set creates at least two new
directions, since the resulting configuration has even order. -/
theorem two_new_directions (h : Critical P) (ha : a ∉ P) :
    2 ≤ (codes (insert a P) \ codes P).card := by
  have hn : ¬ Collinear ℝ (↑(insert a P) : Set ℂ) :=
    fun hc => h.noncol (hc.subset (fun _ hx => mem_insert_of_mem hx))
  have hu := jamison_ungar hn
  rw [card_insert_of_notMem ha,card_lines] at hu
  have he := h.count_add_one
  rw [card_lines] at he
  rw [card_sdiff_of_subset (codes_mono (subset_insert a P))]
  obtain ⟨k,hk⟩ := h.odd
  omega

private theorem new_chords :
    codes (insert b (insert a P)) ⊆
      insert (code (a-b)) (codes (insert a P) ∪ codes (insert b P)) := by
  intro d hd
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hd
  simp only [mem_insert] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy
  · exact (hn (hx.trans hy.symm)).elim
  · exact mem_insert.mpr (Or.inl (by rw [hx,hy,code_sub_swap]))
  · exact mem_insert_of_mem (mem_union_right _ (code_sub_mem
      (mem_insert.mpr (Or.inl hx)) (mem_insert_of_mem hy) hn))
  · exact mem_insert.mpr (Or.inl (by rw [hx,hy]))
  · exact (hn (hx.trans hy.symm)).elim
  · exact mem_insert_of_mem (mem_union_left _ (code_sub_mem
      (mem_insert.mpr (Or.inl hx)) (mem_insert_of_mem hy) hn))
  · exact mem_insert_of_mem (mem_union_right _ (code_sub_mem
      (mem_insert_of_mem hx) (mem_insert.mpr (Or.inl hy)) hn))
  · exact mem_insert_of_mem (mem_union_left _ (code_sub_mem
      (mem_insert_of_mem hx) (mem_insert.mpr (Or.inl hy)) hn))
  exact mem_insert_of_mem (mem_union_left _ (code_sub_mem
    (mem_insert_of_mem hx) (mem_insert_of_mem hy) hn))

/-- The point of an odd critical completion is unique for every even
order. The only possible new direction after adjoining two candidate
points would join those two points. -/
theorem completion_unique_all (ha : Completion P a) (hb : Completion P b) : a = b := by
  by_contra hn
  have he := ha.2.two_new_directions (mem_insert.not.mpr (not_or.mpr ⟨Ne.symm hn,hb.1⟩))
  have hs := new_chords (P:=P) (a:=a) (b:=b)
  rw [hb.codes_eq,ha.codes_eq,union_self] at hs
  rw [ha.codes_eq] at he
  have hsub : codes (insert b (insert a P)) \ codes P ⊆ {code (a-b)} := by
    intro d hd
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    exact mem_singleton.mpr ((mem_insert.mp (hs hd)).resolve_right hn)
  have hu := card_le_card hsub
  rw [card_singleton] at hu
  omega

theorem completion_iff_unique : (∃ a, Completion P a) ↔ ∃! a, Completion P a := by
  refine ⟨?_,fun h => h.exists⟩
  rintro ⟨a,ha⟩
  exact ⟨a,ha,fun _ hb => completion_unique_all hb ha⟩

theorem completion_erase (h : Critical P) (ha : a ∈ P) : Completion (P.erase a) a :=
  ⟨notMem_erase _ _,by rwa [insert_erase ha]⟩

/-- Affine equivalence between punctured configurations uniquely restores
an equivalence of the original configurations carrying the deleted points
to one another. -/
theorem erase_image_iff (hp : Critical P) (hq : Critical Q) (ha : a ∈ P) (hb : b ∈ Q)
    (F : PlaneMap) : (P.erase a).image F = Q.erase b ↔ P.image F = Q ∧ F a = b := by
  constructor
  · intro he
    have hf : F a=b :=
      completion_unique_all (he ▸ (hp.completion_erase ha).image F) (hq.completion_erase hb)
    refine ⟨?_,hf⟩
    calc
      _ = (insert a (P.erase a)).image F := by rw [insert_erase ha]
      _ = _ := by rw [image_insert,he,hf,insert_erase hb]
  rintro ⟨he,hf⟩
  rw [image_erase F.injective,he,hf]

end Directions.Critical
