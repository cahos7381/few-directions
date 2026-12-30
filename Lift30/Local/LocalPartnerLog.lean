module

public import Lift30.Local.LocalPartner
public import Lift30.Local.LocalRowLaw
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Changes of the logarithmic partner distance under both translations -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E]
  {μ : Measure Ω} {F : Flow Ω} {V : Ω → ℤ → E}

omit [MeasurableSpace E] in
private theorem log_affine {a b x y : E} (ha : a ≠ 0) (h : x ≠ y) :
    Real.log ‖a*x+b-(a*y+b)‖ = Real.log ‖x-y‖+Real.log ‖a‖ := by
  rw [add_sub_add_right_eq_sub,← mul_sub,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)),add_comm]

namespace LocalHorizontal

variable (h : LocalHorizontal F μ V)
include h

theorem measurable_mateLog [BorelSpace E] [SecondCountableTopology E] (hs : F.Stationary μ)
    (j : ℤ) : Measurable (fun ω => mateLog F V ω j) := by
  have he := measurable_switch (hs.measurable_mate j) (F:=fun i ω => V ω i) h.measurable
  exact (he.sub (h.measurable 0)).norm.log

theorem mateLog_add (j : ℤ) : ∀ᵐ ω ∂μ, ∀ k,
    mateLog F V ω (j+k)-mateLog F V ω j =
    mateLog F V (F.follow.move j ω) k - mateLog F V (F.follow.move j ω) 0 := by
  filter_upwards [h.injective,ae_all_iff.mpr (h.shift j)] with ω hi hw
  obtain ⟨a,b,ha,he⟩ := hw (F.rank ω j 0)
  have hc (k : ℤ) : mateLog F V (F.follow.move j ω) k =
      mateLog F V ω (j+k) + Real.log ‖a‖ := by
    have hz := he 0
    rw [F.relabel_apply,sub_self] at hz
    rw [mateLog,← F.mate_follow,Flow.follow,he,hz]
    exact log_affine ha (hi.ne (F.mate_ne _ _))
  intro k
  rw [hc,hc,add_zero,add_sub_add_right_eq_sub]

theorem mateLog_space : ∀ᵐ ω ∂μ, ∀ i, ∃ b : ℝ, ∀ j l, F.Swap ω j i l →
    mateLog F V (F.space.move i ω) j = Real.log ‖V ω l-V ω i‖ + b := by
  filter_upwards [h.injective,ae_all_iff.mpr (h.shift 0)] with ω hi hw i
  obtain ⟨a,b,ha,he⟩ := hw i
  refine ⟨Real.log ‖a‖,?_⟩
  intro j l hs
  have hm := F.swap_root ω 0 i j i l
  simp only [Flow.root,F.time.zero,F.initial,sub_self,zero_add] at hm
  have hl := he l
  have h₀ := he i
  simp only [Flow.root,F.time.zero,F.relabel_apply,F.initial,sub_self] at h₀ hl
  rw [mateLog,F.mate_eq (hm.mpr hs),hl,h₀]
  exact log_affine ha (hi.ne (F.swap_ne hs).symm)

end LocalHorizontal
end Directions.BandGap.Lift
