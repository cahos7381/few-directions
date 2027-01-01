/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Extreme.ExtremeRayInitial
public import Critical31.Geometry.CriticalModelCount
public import Critical31.Fan.FanEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

namespace IndexedSpokes.InitialRule

theorem normalise {A : Finset ℝ} {r : ℝ} (h : InitialRule A r 1) (ha : A.Nonempty) :
    ∃ m n : ℕ, A.image (fun x => x/r) = halves m n ∧ m+n = A.card := by
  have hr := h.pr
  have hc : Chains (A.image (fun x => x/r)) := by
    refine ⟨ha.image _,?_,?_⟩
    · intro y hy he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rcases (div_le_one hr).mp he |>.eq_or_lt with hh|hh
      · exact .inl ((div_eq_one_iff_eq hr.ne').mpr hh)
      right
      rw [div_eq_iff hr.ne']
      linarith [h.small _ hx hh]
    · intro y hy he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hh := h.step x hx ((one_lt_div hr).mp he)
      rw [div_one] at hh
      exact mem_image.mpr ⟨x-r,hh,by rw [sub_div,div_self hr.ne']⟩
  obtain ⟨m,n,he⟩ := hc.explicit
  refine ⟨m,n,he,?_⟩
  rw [← halves_card,← he,card_image_of_injective]
  exact fun _ _ => (div_left_inj₀ hr.ne').mp

end IndexedSpokes.InitialRule

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P) {i : ℤ}

theorem row_members (ht : C.T = 1) (j : ℤ) {x : ℝ} (hx : x ∈ C.A j) :
    x • C.p j ∈ P ∧ -(x • C.p j) ∈ P := by
  refine ⟨radii_mem (C.p_ne j) (by rwa [C.actual ht]),?_⟩
  have hh := radii_mem (C.p_ne (j+C.s)) (x:=x) (by rwa [C.actual ht,C.A_turn])
  rwa [C.p_turn,smul_neg] at hh

theorem tricolumnar_of_row (hs : 3 ≤ C.s) (ht : C.T = 1)
    (h : C.indexed.ParallelRow i) : Tricolumnar P := by
  obtain ⟨r,hr,he⟩ := h.start hs ht
  obtain ⟨m,n,hx,hc⟩ := hr.normalise (C.indexed.A_nonempty i)
  let u := (-r) • C.p i
  let v := C.p (i+1)
  have hd : u.re * v.im - v.re * u.im ≠ 0 := by
    rw [mul_comm v.re]
    change det ((-r) • C.p i) (C.p (i+1)) ≠ 0
    rw [det_smul_left]
    exact mul_ne_zero (neg_ne_zero.mpr hr.pr.ne') (C.indexed.adj_pos i).ne'
  let L := changeAxes u.re v.re u.im v.im 0 0 hd
  have hl (z : ℂ) : L z = z.re • u + z.im • v := by
    apply Complex.ext <;> simp [L] <;> ring
  have hn (z : ℂ) : L (-z) = -(L z) := by
    rw [hl,hl,neg_re,neg_im,neg_smul,neg_smul,neg_add]
  have ha (x : ℝ) (hh : x ∈ halves m n) :
      L (x • (1:ℂ)) ∈ P ∧ -(L (x • (1:ℂ))) ∈ P := by
    rw [← hx] at hh
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp hh
    have h₂ : L ((a/r) • (1:ℂ)) = -(a • C.p i) := by
      rw [hl,smul_re,smul_im,one_re,one_im,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,
        zero_smul,add_zero]
      unfold u
      rw [smul_smul,mul_neg,div_mul_cancel₀ _ hr.pr.ne',neg_smul]
    rw [h₂,neg_neg]
    exact (C.row_members ht i h₁).symm
  have hb (z : ℂ) (hz : z ∈ row (C.s-1)) : L z ∈ P ∧ -(L z) ∈ P := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have hy : L (spoke (k:ℝ)) = C.p (i+1+k) := by
      rw [hl]
      change (k:ℝ) • u + (1:ℝ) • v = C.p (i+1+k)
      rw [one_smul]
      exact (h.all_points hs ht he k (mem_range.mp hk)).symm
    rw [hy]
    simpa only [one_smul] using (C.row_members ht (i+1+k) (C.A_one _))
  refine ⟨L.symm,C.s-1,m,n,by omega,?_⟩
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
  rw [card_image_of_injective _ L.symm.injective,C.total,h.weight,rows_card,hc]
  exact le_rfl

end ScaledFan

end Directions.Critical
