/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalWindowLabels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The last gap and the nonparallel source choices in a singleton window. -/

namespace IndexedSpokes

open Complex
variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {i j k m : ℕ} {x y z u v : ℂ} {a b r : ℝ}

theorem det_line_zero (hu : u ≠ 0) (hx : det u x = 0) (hy : det u y = 0) :
    det x y = 0 := by
  unfold det at *
  by_cases hr : u.re = 0
  · have hi : u.im ≠ 0 := fun h => hu (Complex.ext hr h)
    apply mul_left_cancel₀ hi
    linarith only [congrArg (· * y.im) hx,congrArg (· * x.im) hy]
  apply mul_left_cancel₀ hr
  linarith only [congrArg (· * y.re) hx,congrArg (· * x.re) hy]

theorem nonparallel_source (w : ℕ → ℂ) (i : ℕ) (hu : u ≠ 0)
    (hx : det (w i+z) u = 0) (ht : Directions.turn (w 0) (w 1) (w 2) ≠ 0) :
    ∃ j : ℕ, j < 3 ∧ j ≠ i ∧ det u (w j+z) ≠ 0 := by
  by_contra! hn
  have h (j : ℕ) (hj : j<3) : det u (w j+z) = 0 := by
    by_cases hji : j=i
    · rw [hji,det_swap,hx,neg_zero]
    exact hn j hj hji
  have hh (j : ℕ) (hj : j<3) : det u (w j-w 0) = 0 := by
    rw [show w j-w 0 = (w j+z)-(w 0+z) by abel,det_sub_right,h j hj,h 0 (by decide),sub_zero]
  exact ht (det_line_zero hu (hh 1 (by decide)) (hh 2 (by decide)))

theorem line_intersection (hx : det (x+z) u = 0) (hy : det (y+z) v = 0)
    (huv : det u v ≠ 0) : z = (det (x-y) v / det u v) • u - x := by
  have h := decompose u v (x+z) huv
  have he : det (x-y) v = det (x+z) v := by
    rw [det_sub_left,det_add_left]
    rw [det_add_left] at hy
    linarith
  rw [det_swap (x+z) u,hx,neg_zero,zero_div,zero_smul,add_zero,←he] at h
  rw [←h,add_sub_cancel_left]

theorem fixed_label_ne (ho : ∀ i j, i < j → j < 9 → 0 < det (w i) (w j))
    (hm : m < 9) (hu : u ∈ fixedLabels w i m) : u ≠ 0 := by
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,ht,hk⟩ := List.mem_range'.mp hk
  rw [one_mul] at hk
  have hp := ho (k-1) k (by omega) (by omega)
  have h₁ : 0 < det (w (k-1)) u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · rwa [det_add_right,det_self,zero_add]
    exact hp
  intro he
  simp [he,det] at h₁

theorem available_line (ho : ∀ i j, i < j → j < 9 → 0 < det (w i) (w j))
    (hi : i < m-1) (hm : m < 9)
    (hs : ∃ u ∈ sumLabels w i m, det (w i+w m) u = 0) :
    ∃ u ∈ linesTo w i m, u ≠ 0 ∧ det (w i+w m) u = 0 := by
  obtain ⟨u,hu,h⟩ := hs
  rcases List.mem_append.mp hu with hu|hu
  · exact ⟨u,List.mem_append.mpr (Or.inl hu),fixed_label_ne ho hm hu,h⟩
  have he := List.mem_singleton.mp hu
  rw [he] at h
  refine ⟨w (m-1)-w i,List.mem_append.mpr (Or.inr (by simp)),?_,?_⟩
  · intro h'
    have hp := ho _ _ hi (by omega)
    rw [sub_eq_zero.mp h',det_self] at hp
    exact hp.false
  rw [show w (m-1)-w i = (w (m-1)+w m)-(w i+w m) by abel,
    det_sub_right,h,det_self,sub_zero]

end IndexedSpokes

end Directions.Critical
