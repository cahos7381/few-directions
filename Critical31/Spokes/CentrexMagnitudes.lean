/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ} {a : ℝ}

theorem A_nonempty (i : ℤ) : (C.A i).Nonempty := ⟨1, C.one i⟩
theorem d_pos (i : ℤ) : 0 < C.d i := card_pos.mpr (C.A_nonempty i)
theorem pos (ha : a ∈ C.A i) : 0 < a := zero_lt_one.trans_le (C.least i a ha)
theorem M_mem (i : ℤ) : C.M i ∈ C.A i := max'_mem _ _
theorem le_M (ha : a ∈ C.A i) : a ≤ C.M i := le_max' _ _ ha
theorem M_pos (i : ℤ) : 0 < C.M i := C.pos (C.M_mem i)
theorem A_of_d_eq_one (h : C.d i = 1) : C.A i = {1} := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have := C.one i
  rw [hx,mem_singleton] at this
  exact hx.trans (congrArg singleton this.symm)
theorem M_of_d_eq_one (h : C.d i = 1) : C.M i = 1 := by
  have := C.M_mem i
  rwa [C.A_of_d_eq_one h,mem_singleton] at this

theorem adj_pos (i : ℤ) : 0 < det (C.p i) (C.p (i+1)) := by
  have := C.two
  exact C.order i _ (by omega) (by omega)

/-- Ratio recovered directly in the basis of the two shortest points. -/
theorem gap_ratio (i : ℤ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : code (u • C.p i + v • C.p (i+1)) ∈ C.D) :
    ∃ a ∈ C.A i, ∃ b ∈ C.A (i+1), u/v = a/b := by
  have h₁ : 0 < det (C.p i) (u • C.p i + v • C.p (i+1)) := by
    simp only [det_add_right, det_smul_right, det_self, mul_zero, zero_add]
    exact mul_pos hv (C.adj_pos i)
  have h₂ : 0 < det (u • C.p i + v • C.p (i+1)) (C.p (i+1)) := by
    simp only [det_add_left, det_smul_left, det_self, mul_zero, add_zero]
    exact mul_pos hu (C.adj_pos i)
  obtain ⟨a,ha,b,hb,r,hr,he⟩ := C.gap i _ h h₁ h₂
  rw [smul_add, smul_smul, smul_smul] at he
  obtain ⟨rfl,rfl⟩ := (smul_add_inj (C.adj_pos i).ne' he).imp Eq.symm Eq.symm
  exact ⟨a,ha,b,hb,mul_div_mul_left _ _ hr.ne'⟩

def B (C : IndexedSpokes) (i : ℤ) : Finset ℝ :=
  (C.A i).image (· / C.M i)

theorem mem_B {b : ℝ} : b ∈ C.B i ↔ b * C.M i ∈ C.A i := by
  simp only [B, mem_image, div_eq_iff (C.M_pos i).ne']
  exact ⟨fun ⟨_,ha,he⟩ => he ▸ ha, fun h => ⟨_,h,rfl⟩⟩

theorem B_pos {b : ℝ} (hb : b ∈ C.B i) : 0 < b := by
  exact pos_of_mul_pos_left (C.pos (C.mem_B.mp hb)) (C.M_pos i).le

theorem B_le {b : ℝ} (hb : b ∈ C.B i) : b ≤ 1 := by
  exact (mul_le_mul_iff_of_pos_right (C.M_pos i)).mp
    ((C.le_M (C.mem_B.mp hb)).trans_eq (one_mul _).symm)

theorem one_B (i : ℤ) : 1 ∈ C.B i := by
  rw [C.mem_B,one_mul]
  exact C.M_mem i

end IndexedSpokes

end Directions.Critical
