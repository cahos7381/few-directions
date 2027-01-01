/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalModels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Saturated quotients force central symmetry in the two-axis case. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

theorem Saturated.equal_entry {A' B' : Finset ℝ} (h : Saturated A B D)
    (h' : Saturated A' B' D) (he : A.card = A'.card) (hf : B.card = B'.card)
    (hi : i < A.card) (hj : j < B.card) :
    value A i / value B j = value A' i / value B' j := by
  have hi' := hi.trans_eq he
  have hj' := hj.trans_eq hf
  exact idx_inj (h.hit _ (value_mem hi) _ (value_mem hj))
    (h'.hit _ (value_mem hi') _ (value_mem hj'))
    (by have := h.rank' hi hj;have := h'.rank' hi' hj';omega)

theorem eq_values (he : A.card = B.card) (h : ∀ i < A.card, value A i = value B i) :
    A = B := by
  apply eq_of_subset_of_card_le _ he.ge
  intro x hx
  have hh := h _ (idx_lt hx)
  rw [idx_value hx] at hh
  exact hh.symm ▸ value_mem ((idx_lt hx).trans_eq he)

theorem Geometric.explicit {q : ℝ} (h : Geometric E q) :
    E = (powers q E.card).image (fun x => x * value E 0) := by
  have hh (i : ℕ) (hi : i < E.card) : value E i = q^i * value E 0 := by
    simpa using h.jump (i:=0) (n:=i) (by simpa using hi)
  ext x
  constructor
  · intro hx
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr (idx_lt hx)),
      (hh _ (idx_lt hx)).symm.trans (idx_value hx)⟩
  intro hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [←hh _ (mem_range.mp hi)]
  exact value_mem (mem_range.mp hi)

namespace Chart

variable (C : Chart)

theorem axes_right (hr : C.r = 1) : Saturated C.a (C.V 0) (rightWing C.D 0) := by
  have he := C.last_sat
  rwa [show C.last = 0 by simp [last,hr],C.base] at he

theorem axes_right' (hr : C.r = 1) : Saturated C.a' (C.U 0) (rightWing C.D 0) := by
  refine ⟨⟨C.live',C.up _ C.some,C.positive',C.hU _ C.some,?_⟩,?_⟩
  · intro x hx u hu
    have hh := C.low _ C.some _ hx _ hu
    rw [C.base,zero_add] at hh
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hh,div_pos (C.positive' _ hx) (C.hU _ C.some _ hu)⟩,
      sub_zero _⟩
  rw [(C.axes_right hr).full,C.count,C.balance _ C.some]

theorem axes_entries (hr : C.r = 1) (hi : i < C.a.card) (hj : j < (C.U 0).card) :
    value C.a i = value C.a' i ∧ value (C.U 0) j = value (C.V 0) j := by
  have hi' := hi.trans_eq C.count.symm
  have hj' := hj.trans_eq (C.balance _ C.some).symm
  have h₁ := C.first_sat.equal_entry C.first_sat' C.count.symm (C.balance _ C.some).symm hi hj
  have h₂ := (C.axes_right hr).equal_entry (C.axes_right' hr) C.count.symm (C.balance _ C.some) hi hj'
  have hx := C.positive _ (value_mem hi)
  have hx' := C.positive' _ (value_mem hi')
  have hy := C.hU _ C.some _ (value_mem hj)
  have hy' := C.hV _ C.some _ (value_mem hj')
  rw [div_eq_div_iff hy.ne' hy'.ne'] at h₁
  rw [div_eq_div_iff hy'.ne' hy.ne'] at h₂
  exact ⟨mul_right_cancel₀ (add_pos hy hy').ne' (by linarith),
    mul_left_cancel₀ (add_pos hx hx').ne' (by linarith)⟩

theorem axes_equal (hr : C.r = 1) : C.a = C.a' ∧ C.U 0 = C.V 0 := by
  have hm := card_pos.mpr C.live
  exact ⟨eq_values C.count.symm (fun _ hi => (C.axes_entries hr hi (C.fresh C.some)).1),
    eq_values (C.balance _ C.some).symm (fun _ hj => (C.axes_entries hr hm hj).2)⟩

theorem middle_equal (hr : 1 < C.r) : C.a = C.a' := by
  apply eq_of_subset_of_card_le _ C.count.le
  intro x hx
  have := C.opposite_mem hr (C.hmem' C.some) hx
  rwa [C.first_opposite hr,mul_one] at this

end Chart

end Directions.Critical
