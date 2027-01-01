/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Arithmetic.Arithmetic28Cross

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Recovering coordinates from the field of slopes in a prescribed frame. -/

open Arithmetic Complex
variable {P : Finset ℂ} {K : IntermediateField ℚ ℝ} {u z w : ℂ}

private theorem frame_slope (hp : Over K P) (h₀ : 0 ∈ P) (h₁ : 1 ∈ P)
    (hu : u ∈ P) (hx : u.re = 0) (hy : u.im ≠ 0) (huK : u.im ∈ K)
    (hz : z ∈ P) (hw : w ∈ P) : (z-w).im / (z-w).re ∈ K := by
  by_cases hn : (z-w).re=0
  · rw [hn,div_zero]
    exact K.zero_mem
  have hne : z ≠ w := fun h => hn (by rw [h,sub_self,zero_re])
  have hu₀ : u ≠ 0 := fun h => hy (by rw [h,zero_im])
  have hu₁ : u ≠ 1 := fun h => hy (by rw [h,one_im])
  have hc : code u ∈ codes P :=
    mem_codes.mpr ⟨u,hu,0,h₀,hu₀,by rw [sub_zero]⟩
  have hc' : code 1 ∈ codes P :=
    mem_codes.mpr ⟨1,h₁,0,h₀,one_ne_zero,by rw [sub_zero]⟩
  have hd : code (u-1) ∈ codes P := mem_codes.mpr ⟨u,hu,1,h₁,hu₁,rfl⟩
  have hb : code (z-w) ∈ codes P := mem_codes.mpr ⟨z,hz,w,hw,hne,rfl⟩
  let F : PlaneMap := AffineEquiv.refl ℝ ℂ
  have he : P.image F = P := image_id
  have hf := hp.cross (a := code u) (b := code (z-w)) (c := code 1) (d := code (u-1)) F
  rw [he] at hf
  obtain ⟨t,ht,heq⟩ := hf hc hb hc' hd
  have hr : t = det 1 u * det (u-1) (z-w) / (det (z-w) u * det (u-1) 1) :=
    ofReal_injective (heq.trans (ratio_formula (a:=u) (b:=z-w) (c:=1) (d:=u-1) F
      hu₀ (sub_ne_zero.mpr hne) one_ne_zero (sub_ne_zero.mpr hu₁)))
  have eq : (z-w).im / (z-w).re = u.im*(t-1) := by
    rw [hr]
    simp only [det,one_re,one_im,sub_re,sub_im,hx,one_mul,mul_one,mul_zero,sub_zero]
    rw [sub_re] at hn
    field_simp
    ring
  rw [eq]
  exact K.mul_mem huK (K.sub_mem ht K.one_mem)

private theorem frame_point (hp : Over K P) (h₀ : 0 ∈ P) (h₁ : 1 ∈ P)
    (hu : u ∈ P) (hx : u.re = 0) (hy : u.im ≠ 0) (huK : u.im ∈ K)
    (hz : z ∈ P) : PointOver K z := by
  have hs := fun w hw => frame_slope hp h₀ h₁ hu hx hy huK hz (w:=w) hw
  by_cases hn : z.re=0
  · have hh := hs 1 h₁
    have : -z.im ∈ K := by simpa [hn,div_neg_eq_neg_div] using hh
    exact ⟨by rw [hn];exact K.zero_mem,by simpa using K.neg_mem this⟩
  have ha := hs 0 h₀
  have hb := hs u hu
  rw [sub_zero] at ha
  rw [sub_re,sub_im,hx,sub_zero] at hb
  have hc := K.sub_mem ha hb
  rw [←sub_div,sub_sub_cancel] at hc
  have hr := K.div_mem huK hc
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hy] at hr
  have hi := K.mul_mem ha hr
  rw [div_mul_cancel₀ _ hn] at hi
  exact ⟨hr,hi⟩

/-- A prescribed signed coordinate triangle makes the field of the slopes
in an arbitrary affine frame equivalent to membership of the coordinates
in the displayed frame. -/
theorem over_frame (h₀ : 0 ∈ P) (h₁ : 1 ∈ P) (hi : I ∈ P ∨ -I ∈ P) :
    Over K P ↔ ∀ z ∈ P, PointOver K z := by
  refine ⟨fun hp z hz => ?_,of_coordinates⟩
  rcases hi with h|h
  · exact frame_point hp h₀ h₁ h (by simp) (by simp) (by simp) hz
  exact frame_point hp h₀ h₁ h (by simp) (by simp) (by simp) hz

end Directions.Critical
