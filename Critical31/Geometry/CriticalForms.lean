/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalChains

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! From column-by-column data to the symmetric finite sets. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def rowAlong (r : ℕ) (t : ℝ) := (range r).image (fun i : ℕ => spoke (i*t))

theorem mem_model : p ∈ model A Q ↔ p = 0 ∨
    (∃ x ∈ A, p = x • (1:ℂ)) ∨ (∃ x ∈ A, p = x • (-1:ℂ)) ∨ p ∈ Q ∨ -p ∈ Q := by
  unfold model doubled
  rw [mem_insert,mem_union,mem_union,mem_image]
  constructor
  · rintro (he|(ha|hq)|⟨z,hz,h⟩)
    · exact Or.inl he
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact Or.inr (Or.inl ⟨_,hx,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    rw [←h]
    rcases mem_union.mp hz with ha|hq
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact Or.inr (Or.inr (Or.inl ⟨_,hx,(smul_neg _ _).symm⟩))
    exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa))))
  rintro (he|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|hq|hq)
  · exact Or.inl he
  · exact Or.inr (Or.inl (Or.inl (mem_image_of_mem _ hx)))
  · exact Or.inr (Or.inr ⟨_,mem_union_left _ (mem_image_of_mem _ hx),(smul_neg _ _).symm⟩)
  · exact Or.inr (Or.inl (Or.inr hq))
  exact Or.inr (Or.inr ⟨_,mem_union_right _ hq,neg_neg _⟩)

theorem mem_shaft : p ∈ shaft B ↔ ∃ y ∈ B, p = y • I := by
  simp only [shaft,mem_image,eq_comm]

theorem mem_rowAlong : p ∈ rowAlong r t ↔ ∃ i < r, p = spoke (i*t) := by
  simp only [rowAlong,mem_image,mem_range,eq_comm]

namespace Normalized

theorem formal_cases (h : Normalized P) : p ∈ P ↔
    p = 0 ∨ (∃ x ∈ h.chart.a, p = x • (1:ℂ)) ∨
      (∃ x ∈ h.chart.a', p = x • (-1:ℂ)) ∨
      ∃ i < h.chart.r, (∃ x ∈ h.chart.U i, p = x • spoke (h.chart.b i)) ∨
        (∃ x ∈ h.chart.V i, p = x • -spoke (h.chart.b i)) := by
  refine ⟨h.chart_cases,?_⟩
  rintro (rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨i,_,⟨x,hx,rfl⟩|⟨x,hx,rfl⟩⟩)
  · exact h.bal.mem
  · exact radii_mem one_ne_zero hx
  · exact radii_mem (neg_ne_zero.mpr one_ne_zero) hx
  · exact radii_mem (spoke_ne _) hx
  exact radii_mem (neg_ne_zero.mpr (spoke_ne _)) hx

theorem axes_shape (h : Normalized P) (hr : h.chart.r = 1) :
    P = axesModel h.chart.a (h.chart.U 0) := by
  obtain ⟨ha,hb⟩ := h.chart.axes_equal hr
  ext p
  unfold axesModel
  rw [h.formal_cases,←ha,hr,mem_model,mem_shaft,mem_shaft]
  simp [←hb,h.chart.base,show spoke 0 = I from rfl,
    smul_neg,neg_eq_iff_eq_neg]

theorem row_shape (h : Normalized P) (hr : 1 < h.chart.r) :
    P = model h.chart.a (rowAlong h.chart.r (h.chart.X 1)) := by
  ext p
  rw [h.formal_cases,←h.chart.middle_equal hr,mem_model,mem_rowAlong,mem_rowAlong]
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,⟨x,hx,rfl⟩|⟨x,hx,rfl⟩⟩
    · exact Or.inl ⟨i,hi,by rw [h.chart.all_up hr hi hx,one_smul,(h.chart.all_rows hr _ hi).2.2]⟩
    exact Or.inr ⟨i,hi,by rw [h.chart.all_down hr hi hx,one_smul,neg_neg,
      (h.chart.all_rows hr _ hi).2.2]⟩
  rintro (⟨i,hi,he⟩|⟨i,hi,he⟩)
  · refine ⟨i,hi,Or.inl ⟨_,h.chart.hmem hi,?_⟩⟩
    rw [(h.chart.all_rows hr _ hi).2.1,one_smul,(h.chart.all_rows hr _ hi).2.2,he]
  refine ⟨i,hi,Or.inr ⟨_,h.chart.hmem' hi,?_⟩⟩
  rw [h.chart.all_down hr hi (h.chart.hmem' hi),one_smul,(h.chart.all_rows hr _ hi).2.2,
    ←he,neg_neg]

end Normalized

end Directions.Critical
