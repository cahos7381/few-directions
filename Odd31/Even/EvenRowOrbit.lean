/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenRowLine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

variable {i j m n r : ℕ}

def rowFlip (r : ℕ) := changeAxes (-1) (r-1 : ℝ) 0 1 0 0 (by norm_num)

theorem rowFlip_outer (hi : i<r) :
    rowFlip r (spoke (i:ℝ)) = spoke ((r-1-i:ℕ):ℝ) := by
  apply Complex.ext <;>
    simp [rowFlip,spoke,Nat.cast_sub (show i≤r-1 by omega),Nat.cast_sub (show 1≤r by omega)]
  ring

theorem rowFlip_image (r m n : ℕ) :
    (rowModel r m n).image (rowFlip r) = rowModel r m n := by
  have hh (z : ℂ) (hz : z ∈ arm (halves m n) ∪ row r) :
      rowFlip r z ∈ rowModel r m n := by
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have he : rowFlip r (a • (1:ℂ)) = -(a • (1:ℂ)) := by
        apply Complex.ext <;> simp [rowFlip]
      rw [he]
      exact neg_doubled (arm_mem _ ha)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [rowFlip_outer (mem_range.mp hi)]
    exact rows_member _ _ (by rw [mem_range] at hi;omega)
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have h₀ : rowFlip r 0=0 := by apply Complex.ext <;> simp [rowFlip]
    by_cases hn : w=0
    · rw [hn,h₀]
      exact origin_model _ _
    rcases core_sign hw hn with h|h
    · exact hh _ h
    have he : rowFlip r (-w) = -rowFlip r w := by
      rw [affine_linear _ (-w),map_neg,affine_linear _ w,h₀,add_zero,add_zero]
    have hv := neg_doubled (hh _ h)
    rw [he,neg_neg] at hv
    exact hv
  rw [card_image_of_injective _ (rowFlip r).injective]

theorem rowLeader (m n : ℕ) (hi : i<r) :
    ∃ y ∈ row ((r+1)/2), pointOrbit (rowModel r m n) (spoke (i:ℝ)) =
      pointOrbit (rowModel r m n) y := by
  by_cases he : i<(r+1)/2
  · exact ⟨_,mem_image.mpr ⟨i,mem_range.mpr he,rfl⟩,rfl⟩
  refine ⟨_,mem_image.mpr ⟨r-1-i,mem_range.mpr (by omega),rfl⟩,?_⟩
  exact pointOrbit_eq.mpr ⟨_,rowFlip_image _ _ _,rowFlip_outer hi⟩

theorem Match.outer_formula (h : Match (rowModel r m n) (rowModel r m n) F) (a : ℝ) :
    F (spoke a) = a • F 1 + F I := by
  rw [h.coord]
  change a • F 1 + (1:ℝ) • F I = _
  rw [one_smul]

theorem Match.outer_bound (h : Match (rowModel r m n) (rowModel r m n) F)
    (hi : i<r) (hh : (F 1).im=0) (hu : (F I).im=1) :
    0 ≤ (i:ℝ)*(F 1).re + (F I).re ∧ (i:ℝ)*(F 1).re + (F I).re ≤ (r:ℝ)-1 := by
  have he : (F (spoke (i:ℝ))).im = 1 := by
    rw [h.outer_formula,add_im,smul_im,smul_eq_mul,hh,hu,mul_zero,zero_add]
  have hx : F (spoke (i:ℝ)) ∈ row r := by
    rcases model_cases (h.mem (rows_member m n hi)) with ⟨a,_,ha⟩|ha|ha
    · rw [ha] at he
      simp at he
    · exact ha
    have ht := positive_row _ _ ha
    rw [neg_im,he] at ht
    norm_num at ht
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hx
  have he' := congrArg Complex.re hj'
  rw [h.outer_formula,add_re,smul_re,smul_eq_mul] at he'
  change (j:ℝ) = _ at he'
  have hj'' : (j:ℝ)+1 ≤ r := by exact_mod_cast mem_range.mp hj
  rw [←he']
  exact ⟨Nat.cast_nonneg _,by linarith⟩

theorem Match.outer_unique (h : Match (rowModel r m n) (rowModel r m n) F)
    (hr : 2≤r) (hh : (F 1).im=0) (hi : i<(r+1)/2) (hj : j<(r+1)/2)
    (he : F (spoke (i:ℝ)) = spoke (j:ℝ)) : i=j := by
  have hx := congrArg Complex.im he
  have hy := congrArg Complex.re he
  rw [h.outer_formula,add_im,smul_im,smul_eq_mul,hh,mul_zero,zero_add] at hx
  rw [h.outer_formula,add_re,smul_re,smul_eq_mul] at hy
  change (i:ℝ)*(F 1).re+(F I).re=j at hy
  have hb := h.outer_bound (show 0<r by omega) hh hx
  have hc := h.outer_bound (show r-1<r by omega) hh hx
  rw [Nat.cast_sub (show 1≤r by omega),Nat.cast_one] at hc
  rw [Nat.cast_zero,zero_mul,zero_add] at hb
  rcases h.row_slope hr hh with hd|hd
  · rw [hd,one_re,mul_one] at hc hy
    exact Nat.cast_injective (show (i:ℝ)=j by linarith)
  rw [hd,neg_re,one_re,mul_neg_one] at hc hy
  have hg : i+j+1=r := by exact_mod_cast (show (i:ℝ)+j+1=r by linarith)
  omega

end FamilyKey

end Directions.Critical
