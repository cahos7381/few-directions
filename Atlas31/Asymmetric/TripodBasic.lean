/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalBasic
public import Directions.Occupancy.Affine
public import Directions.Reduction.JamisonUngar

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Tripod

open Complex

/-- Three possible ratios for the common four-point arms. -/
structure Valid (q t : ℝ) : Prop where
  grow : 1 < q
  scale : 1 < t
  law : t*q = q+1
  branch : q=t ∨ q=t*t ∨ q=t+t

def axes : Finset ℂ := {1,-I,I-1}

def coeffs (q t : ℝ) : Finset ℝ := {1,q,-t,-(t*q)}

def eval (w : ℂ × ℝ) : ℂ := w.2 • w.1

def shape (q t : ℝ) : Finset ℂ := insert 0 ((axes ×ˢ coeffs q t).image eval)

variable {q t a b : ℝ} {x y z : ℂ}

theorem axes_one : (1:ℂ) ∈ axes := by simp [axes]
theorem axes_negI : -I ∈ axes := by simp [axes]
theorem axes_third : I-1 ∈ axes := by simp [axes]

theorem axes_cases (h : x ∈ axes) : x = 1 ∨ x = -I ∨ x = I-1 := by simpa [axes] using h

theorem axes_nz (h : x ∈ axes) : x ≠ 0 := by
  rcases axes_cases h with rfl|rfl|rfl
  · exact one_ne_zero
  · exact neg_ne_zero.mpr I_ne_zero
  intro hh
  have := congrArg Complex.im hh
  simp at this

theorem axes_card : axes.card = 3 := by
  have h : (1:ℂ) ≠ -I := by intro he; have := congrArg Complex.re he; simp at this
  have h' : (1:ℂ) ≠ I-1 := by intro he; have := congrArg Complex.im he; simp at this
  have h'' : -I ≠ I-1 := by intro he; have := congrArg Complex.re he; simp at this
  simp [axes,h,h',h'']

theorem axes_sum : ∑ x ∈ axes, x = 0 := by
  have h : (1:ℂ) ≠ -I := by intro he; have := congrArg Complex.re he; simp at this
  have h' : (1:ℂ) ≠ I-1 := by intro he; have := congrArg Complex.im he; simp at this
  have h'' : -I ≠ I-1 := by intro he; have := congrArg Complex.re he; simp at this
  simp [axes,h,h',h'']
  ring

theorem axes_eq (hx : x ∈ axes) (hy : y ∈ axes) (ha : a ≠ 0)
    (he : a • x = b • y) : x = y ∧ a = b := by
  have hh : x = y := by
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    rcases axes_cases hx with rfl|rfl|rfl <;> rcases axes_cases hy with rfl|rfl|rfl <;>
      first | rfl | (simp at hr hi; exfalso; apply ha; linarith)
  subst y
  exact ⟨rfl,(smul_left_inj (axes_nz hx)).mp he⟩

theorem mem_coeffs : a ∈ coeffs q t ↔ a=1 ∨ a=q ∨ a=-t ∨ a=-(t*q) := by
  simp [coeffs]

theorem coeff_one : 1 ∈ coeffs q t := mem_coeffs.mpr (Or.inl rfl)
theorem coeff_q : q ∈ coeffs q t := mem_coeffs.mpr (Or.inr (Or.inl rfl))

theorem Valid.coeff_nz (h : Valid q t) (ha : a ∈ coeffs q t) : a ≠ 0 := by
  rcases mem_coeffs.mp ha with rfl|rfl|rfl|rfl <;> linarith [h.grow,h.scale,h.law]

theorem Valid.coeffs_card (h : Valid q t) : (coeffs q t).card = 4 := by
  have hp : t < t*q := lt_mul_of_one_lt_right (by linarith [h.scale]) h.grow
  rw [coeffs,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals
    simp only [mem_insert,mem_singleton,not_or]
    repeat' first | constructor | linarith [h.grow,h.scale,h.law]

theorem mem_shape : z ∈ shape q t ↔ z = 0 ∨ ∃ x ∈ axes, ∃ a ∈ coeffs q t, z = a • x := by
  simp only [shape,mem_insert,mem_image,Prod.exists,mem_product,eval]
  constructor
  · rintro (he|⟨x,a,⟨hx,ha⟩,he⟩)
    · exact Or.inl he
    exact Or.inr ⟨x,hx,a,ha,he.symm⟩
  rintro (he|⟨x,hx,a,ha,he⟩)
  · exact Or.inl he
  exact Or.inr ⟨x,a,⟨hx,ha⟩,he.symm⟩

theorem shape_zero : 0 ∈ shape q t := mem_shape.mpr (Or.inl rfl)
theorem shape_smul (hx : x ∈ axes) (ha : a ∈ coeffs q t) : a • x ∈ shape q t :=
  mem_shape.mpr (Or.inr ⟨_,hx,_,ha,rfl⟩)
theorem shape_axis (hx : x ∈ axes) : x ∈ shape q t := by
  simpa using shape_smul hx (coeff_one (q:=q) (t:=t))

theorem Valid.zero_out (h : Valid q t) : 0 ∉ (axes ×ˢ coeffs q t).image eval := by
  intro hs
  obtain ⟨⟨x,a⟩,hp,he⟩ := mem_image.mp hs
  obtain ⟨hx,ha⟩ := mem_product.mp hp
  exact smul_ne_zero (h.coeff_nz ha) (axes_nz hx) he

theorem Valid.inj (h : Valid q t) : Set.InjOn eval (↑(axes ×ˢ coeffs q t) : Set (ℂ × ℝ)) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
  obtain ⟨hx,ha⟩ := mem_product.mp hx
  obtain ⟨hy,_⟩ := mem_product.mp hy
  exact Prod.ext (axes_eq hx hy (h.coeff_nz ha) he).1 (axes_eq hx hy (h.coeff_nz ha) he).2

theorem Valid.card (h : Valid q t) : (shape q t).card = 13 := by
  rw [shape,card_insert_of_notMem h.zero_out,card_image_of_injOn h.inj,card_product,
    axes_card,h.coeffs_card]

theorem Valid.sum (h : Valid q t) : ∑ z ∈ shape q t, z = 0 := by
  rw [shape,sum_insert h.zero_out,sum_image h.inj,zero_add,sum_product,sum_comm]
  apply sum_eq_zero
  intro y _
  change ∑ x ∈ axes, y • x = 0
  rw [← Finset.smul_sum,axes_sum,smul_zero]

theorem noncol (q t : ℝ) : ¬ Collinear ℝ (shape q t : Set ℂ) := by
  intro h
  have hh := (collinear_iff_code (Ne.symm one_ne_zero) (Ne.symm (neg_ne_zero.mpr I_ne_zero))).mp
    (h.subset (Set.insert_subset shape_zero (Set.insert_subset (shape_axis axes_one)
      (Set.singleton_subset_iff.mpr (shape_axis axes_negI)))))
  rw [sub_zero,sub_zero,code_eq_iff one_ne_zero (neg_ne_zero.mpr I_ne_zero)] at hh
  obtain ⟨r,hr⟩ := hh
  have := congrArg Complex.re hr
  simp at this

end Tripod

end Directions.Critical
