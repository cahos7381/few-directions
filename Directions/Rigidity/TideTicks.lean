module

public import Directions.Rigidity.JamisonBandGapVariable
public import Directions.Rigidity.JamisonBandGapUpper
public import Mathlib.MeasureTheory.Function.Egorov

/-!
# A measurable sequence of density ratios that captures all radii
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff

open Filter MeasureTheory Set Metric BandGap
open scoped Classical Topology ENNReal
variable {μ ν : Measure ℂ} {K E S : Set ℂ} {n k : ℕ} {c e r R M A : ℝ} {p z : ℂ}


def tick (n : ℕ) : ℝ := 1/(n+1)

theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity

theorem tick_tends : Tendsto tick atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall tick_pos⟩

theorem tick_cover (hr : 0 < r) (hn : r ≤ tick n) :
    ∃ k ≥ n, r ≤ tick k ∧ tick k ≤ 2*r := by
  let k := ⌊1/r-1⌋₊
  have h₁ : (n:ℝ)+1 ≤ 1/r := by
    rw [le_div_iff₀ hr,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hn
  have h₂ : (n:ℝ) ≤ 1/r-1 := by linarith
  have h₃ : (k:ℝ) ≤ 1/r-1 := Nat.floor_le ((Nat.cast_nonneg n).trans h₂)
  have h₄ : 1/r-1 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,Nat.le_floor h₂,?_,?_⟩
  · rw [tick,le_div_iff₀ (by positivity),mul_comm,← le_div_iff₀ hr]
    linarith only [h₃]
  · have hh : 1/r ≤ 2*((k:ℝ)+1) := by linarith only [h₄,Nat.cast_nonneg (α:=ℝ) k]
    rw [div_le_iff₀ hr] at hh
    rw [tick,div_le_iff₀ (by positivity)]
    linarith only [hh]

def ratio (μ : Measure ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  μ.real (closedBall z (tick n)) / tick n

def thin (μ : Measure ℂ) := {z | Tendsto (fun n => ratio μ n z) atTop (𝓝 0)}

theorem ratio_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) :
    Measurable (ratio μ n) := by
  have h₀ : MeasurableSet {v : ℂ × ℂ | dist v.2 v.1 ≤ tick n} :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have h₁ : Measurable (fun z => μ (closedBall z (tick n))) :=
    measurable_measure_prodMk_left h₀
  exact h₁.ennreal_toReal.div_const _

theorem thin_measurable (μ : Measure ℂ) [IsFiniteMeasure μ] : MeasurableSet (thin μ) :=
  measurableSet_tendsto _ (ratio_measurable μ)

theorem mem_thin (h : ZeroLineDensity μ z) : z ∈ thin μ :=
  h.comp tick_tends

end Wolff

end Directions
