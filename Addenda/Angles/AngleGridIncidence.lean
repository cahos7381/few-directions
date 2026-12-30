module

public import Directions.Conic.JamisonAngles

/-!
# An elementary determinant bound for signed incidence rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}

def spike (u : Fin n → ℤ) := ∀ i, u i≠0 → u i=1 ∧ ∀ j, j≠ i → u j=0

def edge (u : Fin n → ℤ) := ∃ x y, spike x ∧ spike y ∧ u=x-y

def band (u : Fin n → ℤ) := ∃ x y, edge x ∧ edge y ∧ u=x+y

theorem spike_sum (hu : spike u) (hi : ∃ i,u i≠0) : ∑ i,u i=1 := by
  obtain ⟨i,hi⟩ := hi
  rw [sum_eq_single i (fun j _ hj => (hu _ hi).2 _ hj) (by simp),(hu _ hi).1]

theorem spike_restrict (hu : spike u) {f : Fin m → Fin n} (hf : Function.Injective f) :
    spike (u ∘ f) := by
  intro i hi
  exact ⟨(hu _ hi).1,fun j hj => (hu _ hi).2 (f j) (hf.ne hj)⟩

theorem edge_restrict (hu : edge u) {f : Fin m → Fin n} (hf : Function.Injective f) :
    edge (u ∘ f) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hu
  exact ⟨_,_,spike_restrict hx hf,spike_restrict hy hf,rfl⟩

theorem edge_tip (hu : edge u) (hs : ∑ i,u i≠0) :
    ∃ i, |u i|=1 ∧ ∀ j, j≠ i → u j=0 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hu
  by_cases ha : ∃ i,x i≠0
  · have hb : ¬∃ i,y i≠0 := by
      intro hb
      simp only [Pi.sub_apply,sum_sub_distrib,spike_sum hx ha,spike_sum hy hb,sub_self,ne_eq,
        not_true_eq_false] at hs
    push Not at hb
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,by simp [hb,(hx _ hi).1],fun j hj => by simp [hb,(hx _ hi).2 j hj]⟩
  push Not at ha
  have hb : ∃ i,y i≠0 := by
    by_contra! h
    simp [h,ha] at hs
  obtain ⟨i,hi⟩ := hb
  exact ⟨i,by simp [ha,(hy _ hi).1],fun j hj => by simp [ha,(hy _ hi).2 j hj]⟩

theorem edge_det (h : ∀ i,edge (A i)) : |A.det|≤1 := by
  induction n with
  | zero => rw [det_fin_zero,abs_one]
  | succ n ih =>
    by_cases hs : ∀ i, ∑ j,A i j=0
    · have hh : A.det=0 := by
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨fun _ => 1,fun he => one_ne_zero (congrFun he 0),?_⟩
        ext i
        simpa only [mulVec,dotProduct,mul_one,Pi.zero_apply] using hs i
      rw [hh,abs_zero];decide
    push Not at hs
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj,hh⟩ := edge_tip (h i) hi
    have hv := ih (A:=A.submatrix i.succAbove j.succAbove)
      (fun a => edge_restrict (h _) Fin.succAbove_right_injective)
    rw [det_succ_row A i,sum_eq_single j]
    · rwa [abs_mul,abs_mul,hj,abs_pow,abs_neg,abs_one,one_pow,one_mul,one_mul]
    · intro k _ hk;rw [hh k hk,mul_zero,zero_mul]
    simp

end AngleGrid

end Directions
