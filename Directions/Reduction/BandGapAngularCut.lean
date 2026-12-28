module

public import Directions.Reduction.BandGapAngularTest

/-!
# A continuous cutoff at coincident observer and target
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

def fade (n : ℕ) (z : ℂ) := min 1 ((n:ℝ) * ‖z‖)

def sightTest (f : ℂ → ℝ) (n : ℕ) (p q : ℂ) := fade n (q-p) * f (code (q-p))

theorem fade_cont (n : ℕ) : Continuous (fade n) := by
  unfold fade
  fun_prop

theorem fade_zero (n : ℕ) : fade n 0 = 0 := by simp [fade]

theorem fade_interval (n : ℕ) (z : ℂ) : fade n z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem sight_bounds (hf : UnitTest f) (n : ℕ) (p q : ℂ) :
    0 ≤ sightTest f n p q ∧ sightTest f n p q ≤ fade n (q-p) ∧
      sightTest f n p q ≤ f (code (q-p)) :=
  ⟨mul_nonneg (fade_interval _ _).1 (hf.2 _).1,
    mul_le_of_le_one_right (fade_interval _ _).1 (hf.2 _).2,
    mul_le_of_le_one_left (hf.2 _).1 (fade_interval _ _).2⟩

theorem sight_zero (f : ℂ → ℝ) (n : ℕ) (p : ℂ) : sightTest f n p p = 0 := by
  rw [sightTest, sub_self, fade_zero, zero_mul]

theorem sight_cont (hf : UnitTest f) (n : ℕ) :
    Continuous (Function.uncurry (sightTest f n)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,q⟩
  have hs : Continuous (fun e : ℂ × ℂ => e.2 - e.1) := continuous_snd.sub continuous_fst
  by_cases h : q = p
  · subst q
    rw [ContinuousAt,Function.uncurry_apply_pair,sight_zero]
    have ht : Tendsto (fun e : ℂ × ℂ => fade n (e.2-e.1)) (𝓝 (p,p)) (𝓝 0) := by
      simpa only [Function.comp_def,sub_self,fade_zero] using
        ((fade_cont n).comp hs).tendsto (p,p)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun e => (sight_bounds hf n e.1 e.2).1)
      (fun e => (sight_bounds hf n e.1 e.2).2.1)
  have hc := (code_cont (sub_ne_zero.mpr h)).comp
    (f := fun e : ℂ × ℂ => e.2-e.1) (x := (p,q)) hs.continuousAt
  exact ((fade_cont n).comp hs).continuousAt.mul (hf.1.continuousAt.comp hc)

end BandGap

end Directions
