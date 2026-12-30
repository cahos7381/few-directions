/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoPatch
public import Lift30.Incidence.CapObservationTrace

/-!
# A collinear triple with a skew match forces a line of observers
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Duo

open Complex Corners Grid Views Views.Spread Dilations Observers

variable {A : Finset ℂ} {a b c d e f x y w : ℂ} {t : ℝ}

theorem degenerate (he : c-a = t • (b-a)) (hm : Matches a b c d e f x y) :
    det (x-a) ((1-t) • (d-f)+t • (e-f)) = t*det (b-a) (e-f) := by
  have hc : c = t • (b-a)+a := sub_eq_iff_eq_add.mp he
  obtain ⟨h₁,h₂,h₃⟩ := hm
  rw [hc] at h₃
  simp only [det,sub_re,sub_im,add_re,add_im,smul_re,smul_im,smul_eq_mul] at *
  linear_combination h₃ - (1-t)*h₁ - t*h₂

theorem skew_vector (ht : t ≠ 0) (hu : t ≠ 1) (hd : det (b-a) (e-d) ≠ 0)
    (hw : w = (1-t) • (d-f)+t • (e-f)) (hx : det (x-a) w = t*det (b-a) (e-f)) :
    w ≠ 0 := by
  intro h
  rw [h,show det (x-a) 0 = 0 by simp [det]] at hx
  have h₁ := (mul_eq_zero.mp hx.symm).resolve_left ht
  have h₂ : det (b-a) w = (1-t)*det (b-a) (d-f)+t*det (b-a) (e-f) := by
    rw [hw]
    simp only [det,sub_re,sub_im,add_re,add_im,smul_re,smul_im,smul_eq_mul]
    ring
  rw [h,show det (b-a) 0 = 0 by simp [det],h₁,mul_zero,add_zero] at h₂
  have h₃ := (mul_eq_zero.mp h₂.symm).resolve_left (sub_ne_zero.mpr hu.symm)
  apply hd
  simp only [det,sub_re,sub_im] at h₁ h₃ ⊢
  linear_combination h₁-h₃

theorem line_of_matches (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : turn a b c = 0) (hd : det (b-a) (e-d) ≠ 0)
    (hm : ∀ x ∈ A, ∃ y, Matches a b c d e f x y) : Collinear ℝ (A : Set ℂ) := by
  obtain ⟨t,h₁,h₂⟩ := factor (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hab.symm)
    ((det_iff_ray hab.symm hac.symm).mp ht).symm
  have ht' : t ≠ 1 := fun h => hbc.symm (sub_left_inj.mp (by rwa [h,one_smul] at h₂))
  rcases A.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,coe_empty]
    exact collinear_empty ℝ ℂ
  let w := (1-t) • (d-f) + t • (e-f)
  have hh (x) (hx : x ∈ A) : det (x-a) w = t*det (b-a) (e-f) :=
    degenerate h₂ (hm x hx).choose_spec
  have hn : w ≠ 0 := skew_vector h₁ ht' hd rfl (hh z hz)
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨z,w,?_⟩
  intro p hp
  by_cases he : p=z
  · exact ⟨0,by simp [he]⟩
  have hv : det (p-z) w = 0 := by
    have h := (hh p hp).trans (hh z hz).symm
    simp only [det,sub_re,sub_im] at h ⊢
    linear_combination h
  obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr he) hn).mp
    ((code_eq_iff_det (sub_ne_zero.mpr he) hn).mpr hv)
  exact ⟨r,sub_eq_iff_eq_add.mp hr.symm⟩

end Directions.BandGap.Lift.Duo
