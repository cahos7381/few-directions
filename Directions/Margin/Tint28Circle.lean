module

public import Directions.Margin.Tint28Product
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Almost everywhere approximation by continuous unit colours
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}
open MeasureTheory Filter
open scoped Topology ENNReal
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {Q : ℕ → Finset ℂ}


theorem real_dense (ν : Measure (ℂ × ℂ)) [IsFiniteMeasure ν]
    {f : ℂ × ℂ → ℝ} (hf : MemLp f 1 ν) :
    ∃ g : ℕ → (ℂ × ℂ → ℝ), (∀ n, Continuous (g n)) ∧
      ∀ᵐ p ∂ν, Tendsto (fun n => g n p) atTop (𝓝 (f p)) := by
  obtain ⟨ε,_,hp,hε⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have ht := ENNReal.tendsto_ofReal hε
  rw [ENNReal.ofReal_zero] at ht
  choose g hg _ using fun n => hf.exists_boundedContinuous_eLpNorm_sub_le
    (by simp) (ENNReal.ofReal_pos.mpr (hp n)).ne'
  have hs : Tendsto (fun n => eLpNorm (⇑(g n) - f) 1 ν) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hg n
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f:=fun n => ⇑(g n)) (by simp) hs).exists_seq_tendsto_ae
  exact ⟨fun n => g (φ n),fun _ => (g _).continuous,hφ⟩

theorem unit_dense (ν : Measure (ℂ × ℂ)) [IsFiniteMeasure ν]
    (hu : ∀ w, ‖Z w‖ = 1) (hz : Measurable Z) :
    ∃ G : ℕ → (ℂ × ℂ → ℂ), (∀ n, Continuous (G n)) ∧ (∀ n w, ‖G n w‖ = 1) ∧
      ∀ᵐ p ∂ν, Tendsto (fun n => G n p) atTop (𝓝 (Z p)) := by
  have hf : MemLp (arg ∘ Z) 1 ν := MemLp.of_bound
    (measurable_arg.comp hz).aestronglyMeasurable Real.pi
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_arg_le_pi _)
  obtain ⟨g,hg,h⟩ := real_dense ν hf
  refine ⟨fun n p => Complex.exp ((g n p : ℂ) * I),fun n => ?_,
    fun n p => norm_exp_ofReal_mul_I _,?_⟩
  · fun_prop
  filter_upwards [h] with p hp
  have he := norm_mul_exp_arg_mul_I (Z p)
  rw [hu p,ofReal_one,one_mul] at he
  exact he ▸ (((continuous_ofReal.tendsto _).comp hp).mul_const I).cexp

end BandGap.Tint

end Directions
