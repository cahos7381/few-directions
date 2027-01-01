/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Exceptional.ExtraMixLinear
public import Atlas31.Models.AtlasExtras

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Membership in the doubled catalogue from a two-way signed matching. -/

namespace Cert.Mixed.Extras

variable {m r : List ℕ} {w : Window} {f : Image} {R : Table}
  {t x y : ℝ} {z u v : ℂ} {i j a b : ℕ}

variable {k : Root} {a b p : Atlas.V} {l : V.Lit} {P Q : Finset ℂ}
  {T : List (List Atlas.V)}

theorem strip_mem :
    z ∈ (Atlas.strip m w).flatten.toFinset ↔
    ∃ i < m.length, ∃ a < n m i, w i a = z := by
  simp only [Atlas.strip,List.mem_toFinset,List.mem_flatten,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨s,⟨i,hi,rfl⟩,h⟩
    exact ⟨i,hi,by simpa [List.mem_map] using h⟩
  rintro ⟨i,hi,h⟩
  exact ⟨_,⟨i,hi,rfl⟩,by simpa [List.mem_map] using h⟩

theorem table_mem (h : l ∈ R.flatten) :
    ∃ i < (counts R).length, ∃ a < n (counts R) i, points R i a = l.val := by
  obtain ⟨s,hs,hl⟩ := List.mem_flatten.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hl
  have he : line R i = R[i] := by simp [line,hi]
  exact ⟨i,by rwa [counts_length],a,by rwa [←line_length,he],by simp [points,he,ha]⟩

theorem table_point {a : ℕ} (hi : i < (counts R).length) (ha : a < n (counts R) i) :
    ∃ l ∈ R.flatten, points R i a = l.val := by
  rw [counts_length] at hi
  have he : line R i = R[i] := by simp [line,hi]
  rw [←line_length,he] at ha
  exact ⟨R[i][a],List.mem_flatten.mpr ⟨R[i],List.getElem_mem hi,List.getElem_mem ha⟩,
    by simp [points,he,ha]⟩

theorem from_strip (hf : Fits w t (counts R) (points R))
    (hz : z ∈ (Atlas.strip (counts R) w).flatten.toFinset) :
    ∃ l ∈ R.flatten, l.val.At t z := by
  obtain ⟨i,hi,a,ha,rfl⟩ := strip_mem.mp hz
  obtain ⟨l,hl,he⟩ := table_point hi ha
  exact ⟨l,hl,he ▸ hf i hi a ha⟩

theorem from_table (hf : Fits w t (counts R) (points R)) (hl : l ∈ R.flatten) :
    ∃ z ∈ (Atlas.strip (counts R) w).flatten.toFinset, l.val.At t z := by
  obtain ⟨i,hi,a,ha,he⟩ := table_mem hl
  exact ⟨_,strip_mem.mpr ⟨_,hi,_,ha,rfl⟩,he ▸ hf i hi a ha⟩

theorem doubled_sub (h : P ⊆ doubled Q) : doubled P ⊆ doubled Q := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact mem_insert_self ..
  rcases mem_union.mp hz with h'|h'
  · exact h h'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
  exact neg_doubled (h hx)

theorem extend {x y : ℂ} (h : x ∈ Q) (he : y = x ∨ y = -x) : y ∈ doubled Q := by
  have hx : x ∈ doubled Q := mem_insert_of_mem (mem_union_left _ h)
  rcases he with rfl|rfl
  · exact hx
  exact neg_doubled hx

def paired (k : Root) (a b : Atlas.V) (R : Table) (T : List (List Atlas.V)) : Bool :=
  a.independent k.field b && R.flatten.all safe &&
    (R.flatten.all fun l => T.flatten.any (signed k a b l)) &&
    (T.flatten.all fun p => R.flatten.any fun l => signed k a b l p)

theorem paired_sound (hf : Fits w k.value (counts R) (points R)) (he : paired k a b R T = true) :
    ∃ F : PlaneMap, (Atlas.shape (counts R) w).image F = Atlas.points k.field T := by
  simp only [paired,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at he
  obtain ⟨⟨⟨hd,hs⟩,h₁⟩,h₂⟩ := he
  have hu := Atlas.V.independent_sound hd
  simp only [Atlas.V.independent,Bool.and_eq_true] at hd
  obtain ⟨F,hF,hh⟩ := linear_equiv hu
  refine ⟨F,?_⟩
  rw [Atlas.shape,doubled_image hF,Atlas.points]
  apply Subset.antisymm <;> apply doubled_sub
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨l,hl,h⟩ := from_strip hf hz
    obtain ⟨p,hp,hp'⟩ := h₁ l hl
    rw [hh]
    exact extend (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))
      (signed_at hd.1.1 hd.1.2 h (hs _ hl) hp')
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨l,hl,hl'⟩ := h₂ p hp
  obtain ⟨z,hz,h⟩ := from_table hf hl
  apply extend (mem_image_of_mem F hz)
  rw [hh]
  rcases signed_at hd.1.1 hd.1.2 h (hs _ hl) hl' with hh'|hh'
  · exact Or.inl hh'.symm
  exact Or.inr (by rw [hh',neg_neg])

end Cert.Mixed.Extras


end Directions.Critical
