module

public import Directions.Margin.Sift27Reduction
public import Directions.NearMinimum.ProgressionEnergy

/-!
# Recovering two directed segments from three codes and a common scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}

theorem collinear_factor (h : det u v = 0) (hv : v ≠ 0) : ∃ k : ℝ, u = k • v := by
  by_cases hu : u = 0
  · exact ⟨0,by simp [hu]⟩
  obtain ⟨k,hk⟩ := (code_eq_iff hu hv).mp ((code_eq_iff_det hu hv).mpr h)
  exact ⟨k,hk.symm⟩

theorem parallel_factor (h : code u = code v) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ u = k • v := by
  obtain ⟨k,hk⟩ := (code_eq_iff hu hv).mp h
  exact ⟨k,fun hk' => hu (by rw [← hk,hk',zero_smul]),hk.symm⟩

theorem det_left (u v : ℂ) (k : ℝ) : det (k • u) v = k * det u v := by
  simp [det]; ring

theorem det_right (u v : ℂ) (k : ℝ) : det u (k • v) = k * det u v := by
  simp [det]; ring

theorem det_reverse (u v : ℂ) : det u v = - det v u := by
  unfold det; ring

theorem det_vanish (u : ℂ) : det u u = 0 := by unfold det; ring

theorem zero_by_basis (h : det u v ≠ 0) (ha : det u w = 0) (hb : det v w = 0) :
    w = 0 := by
  by_contra hw
  obtain ⟨k,rfl⟩ := collinear_factor ha hw
  apply h
  rw [det_left,det_reverse w v,hb]
  ring

theorem triangle_pin {u' v' : ℂ} (h : det u v ≠ 0)
    (h₁ : code u' = code u) (h₂ : code v' = code v) (hu : u' ≠ 0) (hv : v' ≠ 0)
    (hscale : u' - v' = k • (u - v)) : u' = k • u ∧ v' = k • v := by
  have hu₀ : u ≠ 0 := by rintro rfl; simp [det] at h
  have hv₀ : v ≠ 0 := by rintro rfl; simp [det] at h
  have hdet : det u u' = 0 := (code_eq_iff_det hu₀ hu).mp h₁.symm
  have hdet' : det v v' = 0 := (code_eq_iff_det hv₀ hv).mp h₂.symm
  rw [smul_sub] at hscale
  have hh : u'-k • u = v'-k • v := by rw [sub_eq_iff_eq_add] at hscale; rw [hscale]; ring
  have he : u'-k • u = 0 := by
    apply zero_by_basis h
    · rw [det_diff,det_right,det_vanish,hdet]; ring
    · rw [hh,det_diff,det_right,det_vanish,hdet']; ring
  exact ⟨sub_eq_zero.mp he, sub_eq_zero.mp (hh.symm.trans he)⟩

end Directions.BandGap.Sift
