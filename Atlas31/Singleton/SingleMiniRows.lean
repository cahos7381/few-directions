/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniThree
public import Atlas31.Singleton.SingleMiniImage

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

open Complex

variable {P : Finset ℂ} (C : ScaledFan P) {i : ℤ}

/-- A unit-determinant step of coefficient two gives the three outer points.
In the four-spoke exception a further unit step gives the central pair. -/
theorem mini_rows (ht : C.T=1) (hd : ∀ i, C.indexed.d i=1) (h : C.indexed.Rec i 2 1)
    (hs : C.s=3 ∨ C.s=4 ∧ C.indexed.Rec (i+1) 1 1) : Tricolumnar P := by
  let u := C.p (i+1) - C.p i
  let v := C.p i
  have hnz : u.re*v.im - v.re*u.im ≠ 0 := by
    rw [mul_comm v.re]
    change det (C.p (i+1) - C.p i) (C.p i) ≠ 0
    rw [det_sub_left,det_self,sub_zero,det_swap,neg_ne_zero]
    exact (C.indexed.adj_pos i).ne'
  let L := changeAxes u.re v.re u.im v.im 0 0 hnz
  have hl (z : ℂ) : L z = z.re • u + z.im • v := by
    apply Complex.ext <;> simp [L] <;> ring
  have hn (z : ℂ) : L (-z) = -L z := by
    rw [hl,hl,neg_re,neg_im,neg_smul,neg_smul,neg_add]
  have hp (j : ℤ) : C.p j ∈ P ∧ -C.p j ∈ P := by
    simpa only [one_smul] using C.row_members ht j (C.A_one _)
  have he : C.p (i+2) = (2:ℝ) • C.p (i+1) - C.p i := by
    simpa only [one_smul] using (show C.p (i+2) = (2:ℝ) • C.p (i+1) - (1:ℝ) • C.p i from h)
  have ha (x : ℝ) (hx : x ∈ halves (C.s-3) 0) :
      L (x • (1:ℂ)) ∈ P ∧ -L (x • (1:ℂ)) ∈ P := by
    rcases hs with hs|⟨hs,h₁⟩
    · simp [halves,hs] at hx
    have hx' : x = 1 := by simpa [halves,hs,range_one] using hx
    rw [hx',one_smul,hl,one_re,one_im,one_smul,zero_smul,add_zero]
    have hh : C.p (i+3) = (1:ℝ) • C.p (i+2) - (1:ℝ) • C.p (i+1) := h₁.step
    have hu : C.p (i+3) = u := by
      rw [hh,one_smul,one_smul,he,two_smul]
      unfold u
      abel
    rw [←hu]
    exact hp _
  have hb (z : ℂ) (hz : z ∈ row 3) : L z ∈ P ∧ -(L z) ∈ P := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have hy : L (spoke (k:ℝ)) = C.p (i+k) := by
      rw [hl]
      change (k:ℝ) • u + (1:ℝ) • v = _
      rw [one_smul]
      rw [mem_range] at hk
      unfold u v
      interval_cases k
      · simp
      · simp
      · rw [Nat.cast_ofNat,Nat.cast_ofNat,he,two_smul,two_smul]
        abel
    rw [hy]
    exact hp _
  refine ⟨L.symm,3,C.s-3,0,by omega,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    refine mem_image.mpr ⟨L z,?_,L.symm_apply_apply z⟩
    rcases mem_model.mp hz with rfl|⟨x,h₁,rfl⟩|⟨x,h₁,rfl⟩|h₁|h₁
    · simpa [hl] using C.bal.mem
    · exact (ha _ h₁).1
    · rw [smul_neg,hn]
      exact (ha _ h₁).2
    · exact (hb _ h₁).1
    · have hy := (hb _ h₁).2
      rwa [hn,neg_neg] at hy
  rw [card_image_of_injective _ L.symm.injective,C.total,C.single_weight hd,rows_card]
  omega

end ScaledFan

end Directions.Critical
