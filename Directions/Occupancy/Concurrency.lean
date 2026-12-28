module

public import Directions.Occupancy.Coordinates

/-!
# The conic from two parallel perspective triangles

Normalize a,b,c to (0,0),(D,0),(0,D) and translate d,e,f to 0,u,v.
If x,y see the corresponding vertices in parallel directions, the three
determinants eliminate y. In these coordinates x=(s,t) satisfies
   -u.im s² + (u.re-v.im) st + v.re t² + D u.im s - D v.re t = 0.
The first coefficient cannot vanish if ab and de are not parallel.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {a b c d e f x y : ℂ} {P : Finset ℂ}

theorem det_affine (a b c d s t : ℝ) (h : a * d - b * c ≠ 0) (x y z w : ℂ) :
    let F := changeAxes a b c d s t h
    det (F x - F y) (F z - F w) = (a * d - b * c) * det (x - y) (z - w) := by
  simp only [det, sub_re, sub_im, changeAxes_re, changeAxes_im]
  ring

def frame (a b c : ℂ) (hd : turn a b c ≠ 0) : PlaneMap :=
  changeAxes (c - a).im (-(c - a).re) (-(b - a).im) (b - a).re
    (-det a (c - a)) (-det (b - a) a)
    (by convert hd using 2; unfold turn det; ring)

theorem frame_re (hd : turn a b c ≠ 0) (z : ℂ) :
    (frame a b c hd z).re = det (z - a) (c - a) := by
  simp only [frame, changeAxes_re, det, sub_re, sub_im]
  ring

theorem frame_im (hd : turn a b c ≠ 0) (z : ℂ) :
    (frame a b c hd z).im = det (b - a) (z - a) := by
  simp only [frame, changeAxes_im, det, sub_re, sub_im]
  ring

theorem frame_det (hd : turn a b c ≠ 0) {p q r s : ℂ} (he : det (p - q) (r - s) = 0) :
    det (frame a b c hd p - frame a b c hd q) (frame a b c hd r - frame a b c hd s) = 0 := by
  unfold frame
  rw [det_affine, he, mul_zero]

theorem frame_b_im (hd : turn a b c ≠ 0) : (frame a b c hd b).im = 0 := by
  rw [frame_im]
  unfold det
  ring

theorem frame_c_re (hd : turn a b c ≠ 0) : (frame a b c hd c).re = 0 := by
  rw [frame_re]
  unfold det
  ring

theorem frame_origin (hd : turn a b c ≠ 0) : frame a b c hd a = 0 := by
  apply Complex.ext <;> simp [frame_re, frame_im, det]

def Matches (a b c d e f x y : ℂ) : Prop :=
  det (x - a) (y - d) = 0 ∧ det (x - b) (y - e) = 0 ∧ det (x - c) (y - f) = 0

theorem Matches.normalize (hd : turn a b c ≠ 0) (hm : Matches a b c d e f x y) :
    let F := frame a b c hd
    Matches 0 (F b) (F c) 0 (F e - F d) (F f - F d) (F x) (F y - F d) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [frame_origin, sub_zero] using frame_det hd hm.1
  · rw [sub_sub_sub_cancel_right]; exact frame_det hd hm.2.1
  · rw [sub_sub_sub_cancel_right]; exact frame_det hd hm.2.2

theorem Matches.eliminate {D : ℝ} (hb₁ : b.re = D) (hb₂ : b.im = 0)
    (hc₁ : c.re = 0) (hc₂ : c.im = D) (hm : Matches 0 b c 0 e f x y) :
    -e.im * x.re ^ 2 + (e.re - f.im) * x.re * x.im + f.re * x.im ^ 2 +
      D * e.im * x.re + -(D * f.re) * x.im + 0 = 0 := by
  obtain ⟨h0, h1, h2⟩ := hm
  simp only [det, sub_zero, sub_re, sub_im, hb₁, hb₂, hc₁, hc₂] at h0 h1 h2
  linear_combination x.re * h1 + x.im * h2 - (x.re + x.im - D) * h0

theorem conic_from_matches (hd : turn a b c ≠ 0) (hne : det (b - a) (e - d) ≠ 0)
    (hm : ∀ x ∈ P, ∃ y, Matches a b c d e f x y) :
    OnConic (P.image (frame a b c hd)) := by
  let F := frame a b c hd
  let u := F e - F d
  let v := F f - F d
  let D := turn a b c
  refine ⟨-u.im, u.re - v.im, v.re, D * u.im, -(D * v.re), 0, Or.inl ?_, ?_⟩
  · have hu : u.im = det (b - a) (e - d) := by
      simp only [u, F, sub_im, frame_im, det, sub_re]
      ring
    exact neg_ne_zero.mpr (hu ▸ hne)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy⟩ := hm x hx
    exact Matches.eliminate (D := D) (frame_re hd b) (frame_b_im hd) (frame_c_re hd)
      (frame_im hd c) (hy.normalize hd)

end Directions
