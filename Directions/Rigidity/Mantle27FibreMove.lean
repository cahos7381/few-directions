module

public import Directions.Rigidity.Mantle27FibreGap

/-!
# Extending exact fibre proportions across arbitrary Borel changes
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {C : Set ℂ} {r : ℝ}
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ} {ε : ℝ}

open scoped symmDiff

theorem change_indicator {w : ℂ → ℝ}
    (hf : Fraction μ f) (hfa : f ≤ᵐ[μ] mark A)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hw : Fraction (μ.restrict D) w) :
    (∫ x, |D.indicator w x-f x| ∂μ) ≤
      (∫ x in D, |w x-f x| ∂μ) + μ.real (A ∆ D) := by
  have hi := ((hw.extend hD).absDiff hf).integrable
  have hj := (hw.absDiff (hf.restrict D)).integrable
  have hj' : Integrable (D.indicator (fun x => |w x-f x|)) μ :=
    (integrable_indicator_iff hD).mpr hj
  rw [← integral_indicator hD,← mark_mass μ (hA.symmDiff hD),
    ← integral_add hj' (fraction_mark (hA.symmDiff hD)).integrable]
  apply integral_mono_ae hi (hj'.fun_add (fraction_mark (hA.symmDiff hD)).integrable)
  filter_upwards [hf.valid,hfa] with x hx he
  by_cases hd : x ∈ D
  · rw [indicator_of_mem hd,indicator_of_mem hd]
    exact le_add_of_nonneg_right (show 0 ≤ mark (A ∆ D) x from by
      by_cases hh : x ∈ A ∆ D <;> simp [mark,hh])
  by_cases ha : x ∈ A
  · simp [hd,ha,mark,mem_symmDiff,abs_of_nonneg hx.1,hx.2]
  have h₀ := le_antisymm (show f x ≤ 0 by simpa [mark,ha] using he) hx.1
  simp [hd,ha,mark,mem_symmDiff,h₀]

theorem Projects.move_mask (h : Projects (μ.restrict A) (realCoord s) f (fun _ => r))
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hf : Fraction μ f)
    (hfa : f ≤ᵐ[μ] mark A) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ g, Fraction μ g ∧ g ≤ᵐ[μ] mark D ∧
      Projects (μ.restrict D) (realCoord s) g (fun _ => r) ∧
      (∫ x, |g x-f x| ∂μ) ≤ 2*μ.real (A ∆ D) := by
  have hπ := (realCoord_continuous s).measurable
  obtain ⟨u,hu,he⟩ := (hf.restrict D).projects hπ
  have h₀ := h.mask_gap he hA hD hf hu hr
  have hc : Fraction (coordMask μ s D) (fun _ => r) :=
    ⟨measurable_const,ae_of_all _ fun _ => hr⟩
  obtain ⟨w,hw,hp,hg⟩ := he.adjust_exactly hπ (hf.restrict D) hu hc
  refine ⟨_,hw.extend hD,hw.extend_le hD,hp.extend hD,?_⟩
  rw [two_mul]
  exact (change_indicator hf hfa hA hD hw).trans (add_le_add_left (hg.trans_le h₀) _)

end Directions.Mantle
