module

public import Directions.Margin.Sift28Basic
public import Directions.Margin.OpenAngle28Compact

/-!
# One rotation avoiding all sample directions and all limiting atoms
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.Turn28

open BandGap BandGap.Sift Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {P : Finset ℂ} {p u : ℂ} {C α : ℝ} {φ : ℕ → ℕ}


theorem ne_zero (hu : ‖u‖ = 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)

theorem injective (hu : ‖u‖ = 1) : Function.Injective (fun z : ℂ => u*z) :=
  fun _ _ h => mul_left_cancel₀ (ne_zero hu) h

theorem unit_sq (hu : ‖u‖ = 1) : ‖u^2‖ = 1 := by rw [norm_pow,hu,one_pow]

theorem exceptional (a d : ℂ) (h : a * d = -1) : -1 / d = a := by
  have hd : d ≠ 0 := fun e => by simp [e] at h
  exact (div_eq_iff hd).mpr h.symm

/-- In the double-angle coordinate the forbidden directions form a countable set.
The same choice works for every sample, including the initial terms. -/
theorem choose (Q : ℕ → Finset ℂ) (Λ : Measure ℂ) [IsFiniteMeasure Λ] :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (∀ i, ∀ d ∈ codes (Q i), u^2 * d ≠ -1) ∧
      (∀ᵐ d ∂Λ, u^2 * d ≠ -1) := by
  let f : ℂ → ℂ := fun d => -1 / d
  have ha : {a | 0 < Λ {d | f d = a}}.Countable :=
    Measure.countable_meas_level_set_pos (μ := Λ) (g := f) (by unfold f; fun_prop)
  have hc := (Set.countable_iUnion (fun i => (codes (Q i)).countable_toSet)).image f
  obtain ⟨s,hs⟩ := (((hc.union ha).preimage wrap_injective).ae_notMem volume).exists
  have hn : ‖axis s‖ ≠ 0 := norm_ne_zero_iff.mpr (axis_ne s)
  let u := ‖axis s‖⁻¹ • axis s
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖axis s‖⁻¹),
      inv_mul_cancel₀ hn]
  have hw : u^2 = wrap s := (code_unit hu).symm.trans (code_smul _ (inv_ne_zero hn))
  refine ⟨u,hu,?_,?_⟩
  · intro i d hd he
    exact hs (.inl ⟨d,Set.mem_iUnion.mpr ⟨i,hd⟩,(exceptional _ _ he).trans hw⟩)
  rw [ae_iff]
  apply measure_mono_null (t := {d | f d = wrap s})
  · intro d hd
    exact (exceptional _ _ (not_not.mp hd)).trans hw
  exact nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hs (.inr h)))

end Directions.Turn28
