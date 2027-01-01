/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalForms

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Identification with the canonical affine models. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def resize (hx : 0 < x) (hy : 0 < y) : PlaneMap :=
  changeAxes (1/x) 0 0 (1/y) 0 0 (by simp [hx.ne',hy.ne'])

theorem resize_zero (hx : 0 < x) (hy : 0 < y) : resize hx hy 0 = 0 := by
  apply Complex.ext <;> simp [resize]

theorem doubled_image (hf : F 0 = 0) (Q : Finset ℂ) :
    (doubled Q).image F = doubled (Q.image F) := by
  have hh : (F ∘ Neg.neg) = (Neg.neg ∘ F) := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,affine_linear F (-z),affine_linear F z,
      map_neg,hf,add_zero,add_zero]
  rw [doubled,doubled,image_insert,hf,image_union,image_image,image_image,hh]

theorem resize_model (hx : 0 < x) (hy : 0 < y) (A : Finset ℝ) (Q : Finset ℂ) :
    (model A Q).image (resize hx hy) =
    model (A.image (fun a => a/x)) (Q.image (resize hx hy)) := by
  unfold model
  rw [doubled_image (resize_zero hx hy),image_union]
  have he : (arm A).image (resize hx hy) = arm (A.image (fun a => a/x)) := by
    rw [arm,arm,image_image,image_image]
    apply image_congr
    intro a _
    apply Complex.ext <;> simp [resize]
    ring
  rw [he]

theorem resize_axes (hx : 0 < x) (hy : 0 < y) (A B : Finset ℝ) :
    (axesModel A B).image (resize hx hy) =
    axesModel (A.image (fun a => a/x)) (B.image (fun b => b/y)) := by
  unfold axesModel
  rw [resize_model]
  have he : (shaft B).image (resize hx hy) = shaft (B.image (fun b => b/y)) := by
    rw [shaft,shaft,image_image,image_image]
    apply image_congr
    intro a _
    apply Complex.ext <;> simp [resize]
    ring
  rw [he]

theorem resize_row (hx : 0 < x) (r : ℕ) :
    (rowAlong r x).image (resize hx zero_lt_one) = row r := by
  rw [rowAlong,row,image_image]
  apply image_congr
  intro i _
  apply Complex.ext <;> simp [spoke,resize]
  field_simp

theorem Geometric.normalize {q : ℝ} (h : Geometric A q) :
    A.image (fun a => a/value A 0) = powers q A.card := by
  by_cases hm : 0 < A.card
  · have hh := h.pos _ (value_mem hm)
    have he : (fun a : ℝ => a/value A 0) ∘ (fun a => a * value A 0) = id := by
      funext a
      exact mul_div_cancel_right₀ _ hh.ne'
    calc
      _ = ((powers q A.card).image (fun a => a * value A 0)).image (fun a => a/value A 0) :=
          congrArg (fun E => E.image (fun a => a/value A 0)) h.explicit
      _ = _ := by rw [image_image,he,image_id]
  rw [card_eq_zero.mp (by omega : A.card = 0)]
  simp [powers]

theorem identify_axes (h : Normalized (P.image F)) (hr : h.chart.r = 1) :
    Bipencil P ∨ ExponentialCross P := by
  have he := h.axes_shape hr
  rcases (show 1 ≤ (h.chart.U 0).card from h.chart.fresh h.chart.some).eq_or_lt with hh|hh
  · left
    refine ⟨F,h.chart.a,h.chart.live,h.chart.positive,?_⟩
    have hu : h.chart.U 0 = {1} := eq_of_subset_of_card_le
      (fun _ hx => mem_singleton.mpr (h.chart.up_eq hh.symm hx h.chart.unit))
      (by rw [card_singleton,hh])
    exact he.trans (by rw [hu])
  right
  have ha : 1 < h.chart.a.card := by have := h.chart.large;omega
  obtain ⟨q,h₁,h₂,_⟩ := h.chart.first_sat.geometric ha hh
  have hx := h₁.pos _ (value_mem (show 0 < h.chart.a.card by omega))
  have hy := h₂.pos _ (value_mem (show 0 < (h.chart.U 0).card by omega))
  refine ⟨F.trans (resize hx hy),q,_,_,h₁.grow,ha,hh,?_⟩
  change P.image ((resize hx hy) ∘ F) = _
  rw [←image_image]
  apply Eq.trans (congrArg (fun Q : Finset ℂ => Q.image (resize hx hy)) he)
  rw [resize_axes,h₁.normalize,h₂.normalize]

theorem identify_rows (h : Normalized (P.image F)) (hr : 1 < h.chart.r) :
    Tricolumnar P := by
  obtain ⟨m,n,he⟩ := (h.chart.scaled_chains hr).explicit
  have hx := h.chart.xpos hr
  refine ⟨F.trans (resize hx zero_lt_one),_,m,n,hr,?_⟩
  change P.image ((resize hx zero_lt_one) ∘ F) = _
  rw [←image_image]
  apply Eq.trans (congrArg (fun Q : Finset ℂ => Q.image (resize hx zero_lt_one)) (h.row_shape hr))
  rw [resize_model,he,resize_row]
  rfl

/-- A long central ray identifies an explicit model up to an affine equivalence. -/
theorem central_models (h : Critical P) (ho : Balanced P o) (v : ℂ)
    (hv : 10000 ≤ (rayPts P o v).card) : LinearFamilies P := by
  obtain ⟨F,_,hh⟩ := h.normalize ho v hv
  rcases (show 1 ≤ hh.chart.r from hh.chart.some).eq_or_lt with hr|hr
  · exact (identify_axes hh hr.symm).imp_right Or.inl
  exact Or.inr (Or.inr (identify_rows hh hr))

end Directions.Critical
