/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedMain
public import Critical31.Geometry.CriticalCrossModels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

theorem PowerList.as_set {A : Finset ℝ} {q : ℝ} (h : PowerList A q) : A = powers q A.card := by
  ext x
  rw [h.mem,powers,mem_image]
  simp only [mem_range]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P)

theorem two_scale (hs : C.s=2) : C.T=1 := by
  rcases C.scale.eq_or_lt with h|h
  · exact h.symm
  obtain ⟨k,hk⟩ := C.odd h
  omega

theorem axis_card (hs : C.s=2) (i : ℤ) :
    P.card = 2*((C.A i).card+(C.A (i+1)).card)+1 := by
  have ht : C.indexed.s=2 := hs
  rw [C.total,←C.indexed.mass_weight i,IndexedSpokes.mass,ht,sum_range_succ,sum_range_succ,
    sum_range_zero,zero_add,Nat.cast_zero,add_zero,Nat.cast_one]
  rfl

theorem two_chart (hs : C.s=2) (i : ℤ) :
    ∃ F : PlaneMap, P.image F = axesModel (C.A i) (C.A (i+1)) := by
  let x := C.p i
  let y := C.p (i+1)
  have hd : x.re*y.im-y.re*x.im ≠ 0 := by
    rw [mul_comm y.re]
    exact (C.indexed.adj_pos i).ne'
  let L := changeAxes x.re y.re x.im y.im 0 0 hd
  have he (z : ℂ) : L z = z.re • x + z.im • y := by
    apply Complex.ext <;> simp [L] <;> ring
  have hn (z : ℂ) : L (-z) = - L z := by
    rw [he,he,neg_re,neg_im,neg_smul,neg_smul,neg_add]
  have hx (a : ℝ) : L (a • (1:ℂ)) = a • C.p i := by
    rw [he]
    simp [x]
  have hy (b : ℝ) : L (b • I) = b • C.p (i+1) := by
    rw [he]
    simp [y]
  have ht := C.two_scale hs
  refine ⟨L.symm,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    refine mem_image.mpr ⟨L z,?_,L.symm_apply_apply _⟩
    rw [axesModel,mem_model,mem_shaft,mem_shaft] at hz
    rcases hz with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩|⟨b,hb,rfl⟩|⟨b,hb,hb'⟩
    · simpa [he] using C.bal.mem
    · rw [hx]
      exact (C.row_members ht i ha).1
    · rw [smul_neg,hn,hx]
      exact (C.row_members ht i ha).2
    · rw [hy]
      exact (C.row_members ht _ hb).1
    · rw [neg_eq_iff_eq_neg.mp hb',hn,hy]
      exact (C.row_members ht _ hb).2
  rw [card_image_of_injective _ L.symm.injective,C.axis_card hs i,
    axes_card (fun _ h => C.A_pos h) (fun _ h => C.A_pos h)]

theorem two_models (hs : C.s=2) : Bipencil P ∨ ExponentialCross P := by
  by_cases h : ∃ j : ℤ, C.indexed.d j=1
  · obtain ⟨j,hj⟩ := h
    obtain ⟨F,hF⟩ := C.two_chart hs (j-1)
    have he : C.A j = {1} := C.indexed.A_of_d_eq_one hj
    rw [sub_add_cancel,he] at hF
    exact Or.inl ⟨F,_,⟨1,C.A_one _⟩,fun _ h => C.A_pos h,hF⟩
  push Not at h
  have hh (i : ℤ) : 1 < C.indexed.d i := by
    have := C.indexed.d_pos i
    have := h i
    omega
  obtain ⟨q,h₁,h₂⟩ := C.indexed.adjacent_powers (hh 0) (hh (0+1))
  obtain ⟨F,hF⟩ := C.two_chart hs 0
  refine Or.inr ⟨F,q,_,_,h₁.grow,hh 0,hh (0+1),?_⟩
  change P.image F = axesModel (powers q (C.indexed.A 0).card)
    (powers q (C.indexed.A (0+1)).card)
  rw [←h₁.as_set,←h₂.as_set]
  exact hF

end ScaledFan

end Directions.Critical
