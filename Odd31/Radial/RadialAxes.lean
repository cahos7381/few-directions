/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialReduce
public import Odd31.Even.EvenAxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! In two lines the radial profile alone suffices. -/

open FamilyKey Complex

variable {P : Finset ℂ} {x y : ℂ} {a b : ℝ} {A B : Finset ℝ}

theorem axis_mem (hu : Axis P x A) {t : ℝ} (ht : 0<t) : t • x ∈ P ↔ t ∈ A := by
  rw [hu.test _ ht.ne',abs_of_pos ht]

theorem axes_le (hu : Axis P x A) (hv : Axis P y B) (hA : Based A) (hB : Based B)
    (ha : 0<a) (hb : 0<b) (he : Agree P 0 (a • x) (b • y)) : a ≤ b := by
  have h := he.scale a⁻¹
  rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul,smul_smul,inv_mul_eq_div,
    axis_mem hv (div_pos hb ha)] at h
  have hm : (1:ℝ) • x ∈ P := (axis_mem hu one_pos).mpr hA.one
  rw [one_smul] at hm
  exact (one_le_div ha).mp (hB.min _ (h.mp hm))

theorem axes_same (hu : Axis P x A) (hv : Axis P y B) (hA : Based A) (hB : Based B)
    (ha : a∈A) (hb : b∈B) (he : Agree P 0 (a • x) (b • y)) : a=b ∧ A=B := by
  have h₁ := hA.pos _ ha
  have h₂ := hB.pos _ hb
  have heq := le_antisymm (axes_le hu hv hA hB h₁ h₂ he)
    (axes_le hv hu hB hA h₂ h₁ he.symm)
  subst b
  refine ⟨rfl,?_⟩
  ext t
  by_cases ht : 0 < t
  · have h := he.scale (t/a)
    rwa [smul_smul,smul_smul,div_mul_cancel₀ _ h₁.ne',axis_mem hu ht,axis_mem hv ht] at h
  exact iff_of_false (fun hm => ht (hA.pos t hm)) (fun hm => ht (hB.pos t hm))

theorem axes (hA : Based A) (hB : Based B) : Separates (axesModel A B) := by
  have hx : Axis (axesModel A B) 1 A := axis_of_model hA.pos (positive_shaft hB.pos)
  have hy := axis_of_axes A hB.pos
  apply doubled_reduce
  intro x hm y hn he
  rcases mem_union.mp hm with hm|hm <;> rcases mem_union.mp hn with hn|hn <;>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm <;> obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
  · rw [(axes_same hx hx hA hA ha hb he).1]
  · obtain ⟨rfl,rfl⟩ := axes_same hx hy hA hB ha hb he
    exact pointOrbit_eq.mpr ⟨_,swap_axes_model A A,by apply Complex.ext <;> simp⟩
  · obtain ⟨rfl,rfl⟩ := axes_same hx hy hA hB hb ha he.symm
    exact pointOrbit_eq.mpr ⟨_,swap_axes_model A A,by apply Complex.ext <;> simp⟩
  rw [(axes_same hy hy hB hB ha hb he).1]

end Radial

end Directions.Critical
