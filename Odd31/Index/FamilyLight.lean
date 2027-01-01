/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyArea

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem light_cases (hm : m+n ≤ 1) :
    m=0 ∧ n=0 ∨ m=1 ∧ n=0 ∨ m=0 ∧ n=1 := by omega

theorem row_extrema (hr : 2 ≤ r) (hm : m+n ≤ 1) :
    Extrema (rowModel r m n) (1 / ((n:ℝ)+1)) ((r:ℝ)-1) where
  low := by
    have h₁ : Occurs (rowModel r m n) 1 :=
      ⟨_,rows_member m n (show 1<r by omega),_,rows_member m n (show 0<r by omega),
        by norm_num [det,spoke]⟩
    by_cases hn : n=0
    · simpa [hn] using h₁
    have hn' : n=1 := by omega
    have hx : (1/2:ℝ) ∈ halves m n :=
      mem_union_right _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
    exact ⟨_,arm_mem (row r) hx,_,rows_member m n (show 0<r by omega),
      by norm_num [det,spoke,hn']⟩
  high := by
    have hp : (2:ℝ) ≤ r := by exact_mod_cast hr
    refine ⟨_,rows_member m n (show r-1<r by omega),_,rows_member m n (show 0<r by omega),?_⟩
    simp [spoke,det,Nat.cast_sub (show 1 ≤ r by omega),abs_of_nonneg (show 0 ≤ (r:ℝ)-1 by linarith)]
  bounds t ho ht := by
    have hp : (2:ℝ) ≤ r := by exact_mod_cast hr
    rcases rows_occurs ho ht with h|⟨i,hi,j,hj,rfl⟩
    · rcases light_cases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [halves] at h
      · have ht' : t=1 := by simpa [halves] using h
        rw [ht']
        norm_num
        linarith
      have ht' : t=1/2 := by simpa [halves] using h
      rw [ht']
      norm_num
      linarith
    constructor
    · have hl : 1 ≤ |(i:ℝ)-j| := int_abs_lower (abs_ne_zero.mp ht) ⟨(i:ℤ)-j,by push_cast;rfl⟩
      exact (div_le_self zero_le_one (by simp)).trans hl
    have hi' : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
    have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]

theorem Match.rows_light (h : Match (rowModel r m n) (rowModel s i j) F)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : m+n ≤ 1) (hi : i+j ≤ 1) :
    (r-1)*(n+1)=(s-1)*(j+1) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨he,hb⟩ := h.extrema (row_extrema hr hm) (row_extrema hs hi)
    (by positivity) (by linarith) (by positivity) (by linarith)
  have he' : |det (F 1) (F I)| * ((j:ℝ)+1) = (n:ℝ)+1 := by
    field_simp at he
    linarith
  have hu : ((r:ℝ)-1)*(n+1)=((s:ℝ)-1)*(j+1) := by
    rw [←hb,mul_assoc,he']
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (show 1 ≤ r by omega),
    ←Nat.cast_sub (show 1 ≤ s by omega)] at hu
  exact_mod_cast hu

theorem rows_unique (h : Match (rowModel r m n) (rowModel s i j) F)
    (hr : 2 ≤ r) (hb : 3 ≤ r ∨ 2 ≤ m+n) (hs : 2 ≤ s) (hc : 3 ≤ s ∨ 2 ≤ i+j) :
    r=s ∧ m=i ∧ n=j := by
  by_cases hm : 2 ≤ m+n
  · exact h.rows_heavy hr hs hm
  by_cases hi : 2 ≤ i+j
  · obtain ⟨h₁,h₂,h₃⟩ := h.symm.rows_heavy hs hr hi
    exact ⟨h₁.symm,h₂.symm,h₃.symm⟩
  have he := h.rows_light hr hs (by omega) (by omega)
  have hh := h.card
  rw [rows_card,rows_card] at hh
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num at he <;> omega

end FamilyKey

end Directions.Critical
