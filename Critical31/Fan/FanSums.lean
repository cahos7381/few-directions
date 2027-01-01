/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.FanRadii

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P) {i j : ℤ} {a b t : ℝ}

theorem noeq (h : i < j) (h' : j < i+C.s) {x y : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) : x • C.p i ≠ y • C.p j := by
  intro he
  have e : det (x • C.p i) (y • C.p j) = 0 := by rw [he,det_self]
  rw [det_smul_left,det_smul_right] at e
  exact mul_ne_zero hx (mul_ne_zero hy (C.p_order h h').ne') e

theorem plus (h : i < j) (h' : j < i+C.s) (ha : a ∈ C.A i) (hb : b ∈ C.A j) :
    code (C.front i • (a • C.p i) + C.back j • (b • C.p j)) ∈ codes P := by
  refine mem_codes.mpr ⟨_,C.front_mem ha,_,C.back_mem hb,?_,by rw [sub_neg_eq_add]⟩
  rw [smul_smul,smul_smul,← neg_smul]
  exact C.noeq h h' (mul_pos (C.front_pos _) (C.A_pos ha)).ne'
    (neg_ne_zero.mpr (mul_pos (C.back_pos _) (C.A_pos hb)).ne')

theorem plus' (h : i < j) (h' : j < i+C.s) (ha : a ∈ C.A i) (hb : b ∈ C.A j) :
    code (C.back i • (a • C.p i) + C.front j • (b • C.p j)) ∈ codes P := by
  refine mem_codes.mpr ⟨_,C.front_mem hb,_,C.back_mem ha,?_,by rw [sub_neg_eq_add,add_comm]⟩
  rw [smul_smul,smul_smul,← neg_smul]
  exact (C.noeq h h' (neg_ne_zero.mpr (mul_pos (C.back_pos _) (C.A_pos ha)).ne')
    (mul_pos (C.front_pos _) (C.A_pos hb)).ne').symm

theorem minus (h : i < j) (h' : j < i+C.s) (ha : a ∈ C.A i) (hb : b ∈ C.A j) :
    code (C.front j • (b • C.p j) - C.front i • (a • C.p i)) ∈ codes P := by
  refine mem_codes.mpr ⟨_,C.front_mem hb,_,C.front_mem ha,?_,rfl⟩
  rw [smul_smul,smul_smul]
  exact (C.noeq h h' (mul_pos (C.front_pos _) (C.A_pos ha)).ne'
    (mul_pos (C.front_pos _) (C.A_pos hb)).ne').symm

theorem minus' (h : i < j) (h' : j < i+C.s) (ha : a ∈ C.A i) (hb : b ∈ C.A j) :
    code (C.back j • (b • C.p j) - C.back i • (a • C.p i)) ∈ codes P := by
  refine mem_codes.mpr ⟨_,C.back_mem ha,_,C.back_mem hb,?_,by rw [neg_sub_neg]⟩
  rw [Ne,neg_inj,smul_smul,smul_smul]
  exact C.noeq h h' (mul_pos (C.back_pos _) (C.A_pos ha)).ne'
    (mul_pos (C.back_pos _) (C.A_pos hb)).ne'

theorem even_dir (h : i < j) (h' : j < i+C.s) (he : Even (j-i)) (ha : a ∈ C.A i)
    (hb : b ∈ C.A j) :
    code (a • C.p i - b • C.p j) ∈ codes P ∧
    code (a • C.p i + C.T • (b • C.p j)) ∈ codes P ∧
    code (C.T • (a • C.p i) + b • C.p j) ∈ codes P := by
  have hd := C.minus h h' ha hb
  have hu := C.plus h h' ha hb
  have hv := C.plus' h h' ha hb
  obtain ⟨hf,hb⟩ := C.same he
  rw [hf,← smul_sub,code_smul _ (C.front_pos _).ne',← code_neg,neg_sub] at hd
  refine ⟨hd,?_⟩
  rw [hb] at hu
  rw [hf] at hv
  rcases C.orient i with ⟨f,g⟩|⟨f,g⟩ <;> rw [f,g,one_smul] at hu hv
  · exact ⟨hu,hv⟩
  exact ⟨hv,hu⟩

theorem odd_dir (h : i < j) (h' : j < i+C.s) (he : Odd (j-i)) (ha : a ∈ C.A i)
    (hb : b ∈ C.A j) :
    code (a • C.p i + b • C.p j) ∈ codes P ∧
    code (C.T • (b • C.p j) - a • C.p i) ∈ codes P ∧
    code (b • C.p j - C.T • (a • C.p i)) ∈ codes P := by
  have hd := C.plus h h' ha hb
  have hu := C.minus h h' ha hb
  have hv := C.minus' h h' ha hb
  obtain ⟨hf,hb⟩ := C.swap he
  rw [hb,← smul_add,code_smul _ (C.front_pos _).ne'] at hd
  refine ⟨hd,?_⟩
  rw [hf] at hu
  rw [hb] at hv
  rcases C.orient i with ⟨f,g⟩|⟨f,g⟩ <;> rw [f,g,one_smul] at hu hv
  · exact ⟨hu,hv⟩
  exact ⟨hv,hu⟩

end ScaledFan

end Directions.Critical
