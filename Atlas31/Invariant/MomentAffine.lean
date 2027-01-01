/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasGeometry
public import Atlas31.Assembly.AtlasClosed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Moment

open Complex

def row (P : Finset ℂ) (x : ℂ) : ℝ := ∑ y ∈ P, (det x y)^2
def score (P : Finset ℂ) : ℝ := (∑ x ∈ P, row P x ^ 2) / (∑ x ∈ P, row P x)^2

variable {P Q : Finset ℂ} {F : PlaneMap}

def multiplier (F : PlaneMap) := det (F 1) (F I)

theorem affine_det (h : F 0 = 0) (x y : ℂ) :
    det (F x) (F y) = multiplier F * det x y := by
  have e (z : ℂ) : F z = z.re • F 1 + z.im • F I := by
    have g (w : ℂ) : F w = F.linear w := by rw [affine_linear F w,h,add_zero]
    rw [g z,g 1,g I,← map_smul,← map_smul,← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [e x,e y]
  simp only [multiplier,det,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  ring

theorem multiplier_ne (h : F 0 = 0) : multiplier F ≠ 0 := by
  have hh : F.symm 0 = 0 := by simpa only [h] using F.symm_apply_apply 0
  have hu := affine_det hh (F 1) (F I)
  rw [AffineEquiv.symm_apply_apply,AffineEquiv.symm_apply_apply] at hu
  change det 1 I = multiplier F.symm * multiplier F at hu
  intro he
  rw [he,mul_zero] at hu
  norm_num [det] at hu

theorem row_image (h : F 0=0) (P : Finset ℂ) (x : ℂ) :
    row (P.image F) (F x) = (multiplier F)^2 * row P x := by
  rw [row,sum_image F.injective.injOn,row,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by rw [affine_det h,mul_pow]

theorem score_image (h : F 0=0) (P : Finset ℂ) : score (P.image F) = score P := by
  have ne := pow_ne_zero 2 (pow_ne_zero 2 (multiplier_ne h))
  rw [score,sum_image F.injective.injOn,sum_image F.injective.injOn,score]
  simp_rw [row_image h,mul_pow]
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_pow,mul_div_mul_left _ _ ne]

theorem invariant {p q : Spec} (h : (model p).image F = model q) :
    score (model p) = score (model q) := by
  have he : F 0 = 0 := fixed_origin (balanced_doubled _) h
  rw [←h,score_image he]

end Moment

end Atlas

end Directions.Critical
