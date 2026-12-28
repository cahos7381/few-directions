module

public import Directions.Margin.Sift27Book
public import Directions.Occupancy.HullFive

/-!
# A quadratic constraint on the original endpoints of three parallel pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}

open Corners

def Align (a u y z : ℂ) : Prop := det (y-a) (z-u) = 0

def profile (a b c u v w y : ℂ) :=
  det (y-a) (c-a) * det (y-b) (u-v) - det (y-a) (b-a) * det (y-c) (u-w)

theorem align_sub (h₁ : Align a u y z) (h₂ : Align b v y z) :
    det (b-a) (z-u) = det (y-b) (u-v) := by
  simp only [Align,det,sub_re,sub_im] at h₁ h₂ ⊢
  linarith

theorem det_exchange (x b c z : ℂ) :
    det x c * det b z - det x b * det c z = det b c * det x z := by
  unfold det; ring

theorem profile_vanish (h₁ : Align a u y z) (h₂ : Align b v y z) (h₃ : Align c w y z) :
    profile a b c u v w y = 0 := by
  rw [profile,← align_sub h₁ h₂,← align_sub h₁ h₃,det_exchange,show det (y-a) (z-u)=0 from h₁,
    mul_zero]

theorem profile_coeff (a b c u v w : ℂ) :
    ∃ r : Coeff, ∀ y, eval y r = profile a b c u v w y := by
  obtain ⟨p,hp⟩ := two_lines a c b (b+(u-v))
  obtain ⟨q,hq⟩ := two_lines a b c (c+(u-w))
  refine ⟨p-q,fun y => ?_⟩
  rw [map_sub,hp,hq]
  simp only [profile,turn,add_sub_cancel_left]
  rw [det_reverse (y-a) (c-a),det_reverse (y-b) (u-v),
    det_reverse (y-a) (b-a),det_reverse (y-c) (u-w)]
  ring

theorem profile_zero {X : Finset ℂ} (h : ¬OnConic X)
    (hv : ∀ y ∈ X, profile a b c u v w y = 0) :
    ∀ y, profile a b c u v w y = 0 := by
  obtain ⟨r,hr⟩ := profile_coeff a b c u v w
  have he : r = 0 := by
    by_contra hn
    exact h (on_conic.mpr ⟨r,hn,fun y hy => (hr y).trans (hv y hy)⟩)
  intro y
  rw [← hr,he,map_zero]

end Directions.BandGap.Sift
