/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.FanGaps
public import Critical31.Spokes.CentrexDet
public import Critical31.Fan.CriticalFanBuild

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Half-open angular intervals between consecutive occupied rays. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace OrderedFan

variable (C : OrderedFan P) {l j' k' : ℤ}

theorem next_det (i : ℤ) : 0 < det (C.e i) (C.e (i+1)) :=
  C.order _ _ (by omega) (by have := C.two;omega)

theorem nonnegative (i j : ℤ) (h₁ : i ≤ j) (h₂ : j ≤ i+C.s) :
    0 ≤ det (C.e i) (C.e j) := by
  rcases h₁.eq_or_lt with rfl|h₁
  · rw [det_self]
  rcases h₂.eq_or_lt with rfl|h₂
  · rw [C.turn,det_neg_right,det_self,neg_zero]
  exact (C.order _ _ h₁ h₂).le

def InSector (i : ℤ) (z : ℂ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ z = code (a • C.e i + b • C.e (i+1))

theorem sector_start (i : ℤ) : C.InSector i (code (C.e i)) :=
  ⟨1,0,zero_lt_one,le_rfl,by simp⟩

theorem separated (i j : ℤ) (hl : i < j) (hu : j < i+C.s)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d) :
    0 < det (a • C.e i + b • C.e (i+1)) (c • C.e j + d • C.e (j+1)) := by
  rw [det_lin,det_add_right,det_add_right,det_smul_right,det_smul_right,det_smul_right,
    det_smul_right]
  have h₁ := mul_pos hc (C.order _ _ hl hu)
  have h₂ := mul_nonneg hd (C.nonnegative i (j+1) (by omega) (by omega))
  have h₃ := mul_nonneg hc.le (C.nonnegative (i+1) j (by omega) (by omega))
  have h₄ := mul_nonneg hd (C.nonnegative (i+1) (j+1) (by omega) (by omega))
  exact add_pos_of_pos_of_nonneg (mul_pos ha (add_pos_of_pos_of_nonneg h₁ h₂))
    (mul_nonneg hb (add_nonneg h₃ h₄))

theorem sectors_disjoint (i j : ℤ) (hl : i < j) (hu : j < i+C.s)
    (h₁ : C.InSector i z) (h₂ : C.InSector j z) : False := by
  obtain ⟨a,b,ha,hb,he⟩ := h₁
  obtain ⟨c,d,hc,hd,hf⟩ := h₂
  have hh := C.separated i j hl hu ha hb hc hd
  have hx : a • C.e i + b • C.e (i+1) ≠ 0 := by
    intro h; rw [h] at hh; simp [det] at hh
  have hy : c • C.e j + d • C.e (j+1) ≠ 0 := by
    intro h; rw [h] at hh; simp [det] at hh
  exact hh.ne' ((code_eq_iff_det hx hy).mp (he.symm.trans hf))

theorem code_period : Function.Periodic (fun i : ℤ => code (C.e i)) C.s := by
  intro i
  simp only [C.turn,code_neg]

theorem reduce (i j : ℤ) :
    ∃ l : ℤ, i ≤ l ∧ l < i+C.s ∧ code (C.e j) = code (C.e l) := by
  have hs : (0:ℤ) < C.s := by have := C.two;omega
  have h₁ := Int.emod_nonneg (j-i) hs.ne'
  have h₂ := Int.emod_lt_of_pos (j-i) hs
  refine ⟨i+(j-i)%C.s,by omega,by omega,?_⟩
  rw [Int.emod_def,show i+(j-i-C.s*((j-i)/(C.s:ℤ))) =
    j - ((j-i)/C.s) * (C.s:ℤ) by ring]
  simpa using ((C.code_period.int_mul ((j-i)/C.s)).sub_eq j).symm

theorem no_between (i : ℤ) (hz : z ∈ P)
    (hl : 0 < det (C.e i) z) (hu : 0 < det z (C.e (i+1))) : False := by
  have hn : z ≠ 0 := by intro h; rw [h] at hl; simp [det] at hl
  obtain ⟨j,a,ha,he⟩ := C.cover _ hz hn
  obtain ⟨l,hi,hj,hh⟩ := C.reduce i j
  have hc : code z = code (C.e l) := by
    rw [he,code_smul _ (radii_pos (C.ne _) ha).ne',hh]
  rcases hi.eq_or_lt with rfl|hi
  · exact hl.ne' ((code_eq_iff_det (C.ne _) hn).mp hc.symm)
  have hv := C.next_det i
  apply C.sectors_disjoint i l hi hj _ (C.sector_start l)
  refine ⟨_,_,div_pos hu hv,(div_pos hl hv).le,?_⟩
  rw [←decompose _ _ _ hv.ne']
  exact hc.symm

end OrderedFan

end Directions.Critical
