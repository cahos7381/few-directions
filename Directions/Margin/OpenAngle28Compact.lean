module

public import Directions.Margin.Tint28Weak
public import Directions.Rigidity.BandGapAbsoluteExtract
public import Directions.Margin.Rank28Planar

/-!
# Compactness of the direction measure for an arbitrary asymptotic ratio
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.OpenAngle28

open BandGap Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {γ : Measure ℝ} {p : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

def Upper (Q : ℕ → Finset ℂ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ((lines (Q i)).card : ℝ) ≤ (c+ε) * (Q i).card

theorem upper (hm : ∀ i, ((lines (Q i)).card : ℝ) ≤ c * (Q i).card) : Upper Q c := by
  intro ε hε
  exact Eventually.of_forall fun i =>
    (hm i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (by positivity))

theorem ratio (hs : Tendsto (fun i => (Q i).card) atTop atTop) (hm : Upper Q c) :
    ∃ (φ : ℕ → ℕ) (d : ℝ), StrictMono φ ∧ d ∈ Set.Icc (0:ℝ) c ∧
      (∀ i, (codes (Q (φ i))).Nonempty) ∧
      Tendsto (fun i => directionRatio (Q (φ i))) atTop (𝓝 d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hs.eventually (eventually_gt_atTop 1)).and
    (hm 1 zero_lt_one))
  let ψ := fun i : ℕ => N+i
  have hψ : StrictMono ψ := fun i j h => Nat.add_lt_add_left h N
  have hh (i) := hN (ψ i) (Nat.le_add_right _ i)
  have hn (i) : 0 < (Q (ψ i)).card := lt_trans zero_lt_one (hh i).1
  have hI (i) : directionRatio (Q (ψ i)) ∈ Set.Icc (0:ℝ) (c+1) :=
    ⟨by unfold directionRatio; positivity,ratio_upper (hn i) (hh i).2⟩
  obtain ⟨d,hd,σ,hσ,hlim⟩ := isCompact_Icc.tendsto_subseq hI
  refine ⟨ψ ∘ σ,d,hψ.comp hσ,⟨hd.1,?_⟩, fun i => code_nonempty (hh (σ i)).1,hlim⟩
  by_contra! h
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr h)
  obtain ⟨i,hi,hj⟩ := ((hlim.eventually_const_lt (show c+ε < d by linarith)).and
    ((hψ.comp hσ).tendsto_atTop.eventually (hm ε hε))).exists
  exact hi.not_ge (ratio_upper (hn (σ i)) hj)

theorem compact (hs : Tendsto (fun i => (Q i).card) atTop atTop) (hm : Upper Q c) :
    ∃ (φ : ℕ → ℕ) (Λ : Measure ℂ), StrictMono φ ∧ DirectionLimit (Q ∘ φ) Λ ∧
      IsFiniteMeasure Λ ∧ Λ.real Set.univ ≤ c ∧ (∀ᵐ d ∂Λ, ‖d‖ = 1) := by
  obtain ⟨ψ,d,hψ,hd,hp,hr⟩ := ratio hs hm
  obtain ⟨σ,ν,hσ,hν,hl⟩ := extract_codes (Q := Q ∘ ψ) hp
  refine ⟨ψ ∘ σ,ENNReal.ofReal d • ν,hψ.comp hσ,?_,⟨?_⟩,?_,?_⟩
  · intro g hg
    rw [integral_smul_measure,ENNReal.toReal_ofReal hd.1,smul_eq_mul]
    exact ((hr.comp hσ.tendsto_atTop).mul (real_empirical_limit hl g hg)).congr'
      (Eventually.of_forall fun i => weighted_test (hp (σ i)) g)
  · rw [_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real,_root_.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ENNReal.toReal_ofReal hd.1]
    exact hd.2
  rw [ae_iff,_root_.smul_apply,smul_eq_mul,ae_iff.mp
    (code_support (Q:=Q ∘ (ψ ∘ σ)) (fun i => hp (σ i)) hl),mul_zero]

end Directions.OpenAngle28
