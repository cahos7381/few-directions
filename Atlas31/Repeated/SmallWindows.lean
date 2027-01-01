/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallRead

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

namespace IndexedSpokes

variable {C : IndexedSpokes} {q a b r t : ℝ} {m n : ℕ}

theorem TripleForm.listed_eq (h : C.TripleForm m n r t) (q : ℝ) :
    ∃ i : ℤ, C.listed q i = threeRows q m n r t := by
  obtain ⟨hs,i,h₀,h₁,h₂,he⟩ := h
  have hz : C.readMap i (C.p (i+2)) = ⟨-r,t⟩ := (C.read_iff _ _ _).mpr he
  refine ⟨i,?_⟩
  rw [listed,hs,show List.range 3 = [0,1,2] by rfl]
  simp only [threeRows,List.map_cons,List.map_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    add_zero,h₀,h₁,h₂,C.read_first,C.read_second,hz]

theorem QuadForm.listed_eq (h : C.QuadForm a b) (q : ℝ) (hab : a*b=2) :
    ∃ i : ℤ, C.listed q i = fourRows q a b := by
  obtain ⟨hs,hd,i,h₂,h₃⟩ := h
  have hz : C.readMap i (C.p (i+2)) = ⟨-1,a⟩ := by
    rw [C.read_iff]
    change C.p (i+2) = (-1:ℝ) • C.p i + a • C.p (i+1)
    rw [neg_smul,one_smul,h₂]
  have hw : C.readMap i (C.p (i+3)) = ⟨-b,1⟩ := by
    rw [C.read_iff]
    change C.p (i+3) = (-b) • C.p i + (1:ℝ) • C.p (i+1)
    rw [h₃,h₂,smul_add,smul_smul,mul_comm b a,hab]
    module
  refine ⟨i,?_⟩
  rw [listed,hs,show List.range 4 = [0,1,2,3] by rfl]
  simp only [fourRows,List.map_cons,List.map_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    add_zero,hd,C.read_first,C.read_second,hz,hw]

theorem PentaForm.listed_eq (h : C.PentaForm q) (he : q^2=q+1) :
    ∃ i : ℤ, C.listed q i = fiveRows q := by
  obtain ⟨hs,hd,hp⟩ := h
  have h₂ : C.p 2 = (-1:ℝ) • C.p 0 + q • C.p 1 := by simpa using hp 0
  have h₃ : C.p 3 = (-q) • C.p 0 + q • C.p 1 := by
    have hh : C.p 3 = - C.p 1 + q • C.p 2 := by simpa using hp 1
    rw [hh,h₂,smul_add,smul_smul,smul_smul,←sq,he]
    module
  have h₄ : C.p 4 = (-q) • C.p 0 + (1:ℝ) • C.p 1 := by
    have hh : C.p 4 = - C.p 2 + q • C.p 3 := by simpa using hp 2
    rw [hh,h₂,h₃,smul_add,smul_smul,smul_smul,mul_neg,←sq,he]
    module
  have hz : C.readMap 0 (C.p 2) = ⟨-1,q⟩ := (C.read_iff _ _ _).mpr h₂
  have hw : C.readMap 0 (C.p 3) = ⟨-q,q⟩ := (C.read_iff _ _ _).mpr h₃
  have hv : C.readMap 0 (C.p 4) = ⟨-q,1⟩ := (C.read_iff _ _ _).mpr h₄
  have hu : C.readMap 0 (C.p 1) = I := C.read_second 0
  refine ⟨0,?_⟩
  rw [listed,hs,show List.range 5 = [0,1,2,3,4] by rfl]
  simp only [fiveRows,List.map_cons,List.map_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    zero_add,hd,C.read_first,hu,hz,hw,hv]

end IndexedSpokes

end Directions.Critical
