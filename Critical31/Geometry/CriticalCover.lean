/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRealization

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Two lines through the centre or three parallel lines. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem Normalized.axes (h : Normalized P) (hr : h.chart.r = 1) (hp : p ∈ P) :
    p.im = 0 ∨ p.re = 0 := by
  rcases h.chart_cases hp with rfl|⟨x,_,rfl⟩|⟨x,_,rfl⟩|⟨i,hi,hh⟩
  · simp
  · simp
  · simp
  have he : i = 0 := by omega
  right
  rcases hh with ⟨x,_,rfl⟩|⟨x,_,rfl⟩ <;> simp [he,h.chart.base,spoke]

theorem Normalized.parallel (h : Normalized P) (hr : 1 < h.chart.r) (hp : p ∈ P) :
    p.im = 0 ∨ p.im = 1 ∨ p.im = -1 := by
  rcases h.chart_cases hp with rfl|⟨x,_,rfl⟩|⟨x,_,rfl⟩|⟨i,hi,hh⟩
  · simp
  · simp
  · simp
  rcases hh with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · simp [h.chart.all_up hr hi hx,spoke]
  simp [h.chart.all_down hr hi hx,spoke]

theorem independent_axes (F : PlaneMap) : ray (F.linear 1) ≠ ray (F.linear I) := by
  have hu := F.linear.map_ne_zero_iff.mpr (show (1:ℂ) ≠ 0 from one_ne_zero)
  have hw := F.linear.map_ne_zero_iff.mpr I_ne_zero
  rw [Ne,ray_eq_iff hu hw,code_eq_iff hu hw]
  rintro ⟨t,ht⟩
  rw [←map_smul,F.linear.injective.eq_iff] at ht
  have := congrArg Complex.re ht
  simp at this

def Axes (P : Finset ℂ) (o u w : ℂ) :=
  ∀ p ∈ P, ∃ t : ℝ, p = o + t • u ∨ p = o + t • w

def ThreeParallel (P : Finset ℂ) (o u w : ℂ) :=
  ∀ p ∈ P, ∃ t : ℝ, p = o + t • u ∨ p = o + w + t • u ∨ p = o - w + t • u

theorem axes_pulled (hf : F o = 0) (h : ∀ p ∈ P.image F, p.im = 0 ∨ p.re = 0) :
    Axes P o (F.symm.linear 1) (F.symm.linear I) := by
  intro p hp
  have he : p = o + F.symm.linear (F p) := by
    rw [←sub_zero (F p),←affine_sub,F.symm_apply_apply,←hf,F.symm_apply_apply,add_sub_cancel]
  rcases h (F p) (mem_image_of_mem _ hp) with hh|hh
  · refine ⟨(F p).re,Or.inl (he.trans ?_)⟩
    rw [←map_smul,show (F p).re • (1:ℂ) = F p by apply Complex.ext <;> simp [hh]]
  refine ⟨(F p).im,Or.inr (he.trans ?_)⟩
  rw [←map_smul,show (F p).im • I = F p by apply Complex.ext <;> simp [hh]]

theorem parallel_pulled (hf : F o = 0)
    (h : ∀ p ∈ P.image F, p.im = 0 ∨ p.im = 1 ∨ p.im = -1) :
    ThreeParallel P o (F.symm.linear 1) (F.symm.linear I) := by
  intro p hp
  have he : p = o + F.symm.linear (F p) := by
    rw [←sub_zero (F p),←affine_sub,F.symm_apply_apply,←hf,F.symm_apply_apply,add_sub_cancel]
  refine ⟨(F p).re,?_⟩
  rcases h (F p) (mem_image_of_mem _ hp) with hh|hh|hh
  · left
    apply he.trans
    rw [←map_smul,show (F p).re • (1:ℂ) = F p by apply Complex.ext <;> simp [hh]]
  · right
    left
    apply he.trans
    rw [add_assoc,←map_smul,←map_add,show I + (F p).re • (1:ℂ) = F p by
      apply Complex.ext <;> simp [hh]]
  right
  right
  apply he.trans
  rw [sub_eq_add_neg,add_assoc,←map_smul,←map_neg,←map_add,
    show -I + (F p).re • (1:ℂ) = F p by apply Complex.ext <;> simp [hh]]

/-- A long central ray forces containment in a pencil of two lines through
the centre or a family of three parallel lines, one containing the centre. -/
theorem central_cover (h : Critical P) (ho : Balanced P o) (v : ℂ)
    (hv : 10000 ≤ (rayPts P o v).card) :
    ∃ u w : ℂ, u ≠ 0 ∧ w ≠ 0 ∧ ray u ≠ ray w ∧ (Axes P o u w ∨ ThreeParallel P o u w) := by
  obtain ⟨F,hf,hh⟩ := h.normalize ho v hv
  refine ⟨_,_,F.symm.linear.map_ne_zero_iff.mpr one_ne_zero,F.symm.linear.map_ne_zero_iff.mpr
    I_ne_zero,independent_axes F.symm,?_⟩
  rcases (show 1 ≤ hh.chart.r from hh.chart.some).eq_or_lt with hr|hr
  · exact Or.inl (axes_pulled hf (fun _ hp => hh.axes hr.symm hp))
  exact Or.inr (parallel_pulled hf (fun _ hp => hh.parallel hr hp))

end Directions.Critical
