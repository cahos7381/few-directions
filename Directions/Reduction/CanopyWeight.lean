module

public import Directions.Reduction.CanopyExtract

/-!
# Subsamples of positive limiting relative size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}


theorem scale_empirical [IsProbabilityMeasure ρ] (hk : EmpiricalLimit S ρ)
    (hb : Portion Q (fun n => (S n).card) β) (hβ : 0<β)
    (f : ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun i => Frost.average (Q i).card (S i) f) atTop
      (𝓝 (∫ x, f x ∂(ENNReal.ofReal β • ρ))) := by
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hβ.le]
  apply (hb.mul (real_empirical_limit hk f hf)).congr'
  filter_upwards [hb.pos hβ] with i hi
  have hn : ((S i).card:ℝ) ≠ 0 := by positivity
  change ((S i).card:ℝ)/(Q i).card * ((∑ p∈S i, f p)/(S i).card) =
      (∑ p∈S i, f p)/(Q i).card
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hn]

variable [IsFiniteMeasure μ]

theorem picked (h : Cloud atTop Q R μ C α B) (hs : ∀ᶠ i in atTop, S i ⊆ R i)
    (hb : Portion Q (fun n => (S n).card) β) (hβ : 0<β) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ℂ), StrictMono φ ∧ IsFiniteMeasure ν ∧ ν ≤ μ ∧
      ν.real Set.univ=β ∧ Cloud atTop (Q ∘ φ) (S ∘ φ) ν C α B := by
  have ha : ∀ᶠ i in atTop, (S i).Nonempty ∧
      (↑(S i):Set ℂ) ⊆ Metric.closedBall 0 B := by
    filter_upwards [h.bound,h.sub,hs,hb.pos hβ] with i hi hr hu hh
    refine ⟨card_pos.mp hh,fun x hx => ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hi x (hr (hu hx))
  obtain ⟨ψ,hψ,hh⟩ := extraction_of_frequently_atTop ha.frequently
  obtain ⟨σ,ρ,hσ,hρ,he⟩ := empirical_subsequence (P:=S ∘ ψ) (fun i => (hh i).1)
    (isCompact_closedBall (0:ℂ) B) (fun i => (hh i).2)
  let φ := ψ ∘ σ
  have hφ : StrictMono φ := hψ.comp hσ
  let ν := ENNReal.ofReal β • ρ
  have hf : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top
  have hw := scale_empirical (Q:=Q ∘ φ) (S:=S ∘ φ) he (hb.along hφ) hβ
  have hk := along h hφ
  have hu : ∀ᶠ i in atTop, (S ∘ φ) i ⊆ (R ∘ φ) i := hφ.tendsto_atTop.eventually hs
  have hl : ν ≤ μ := averages hk hu hw
  refine ⟨φ,ν,hφ,hf,hl,?_,h.pos,h.exponent,hk.size,?_,hk.count,hk.bound,
    ae_mono hl hk.compact,hw⟩
  · unfold ν
    rw [measureReal_def,smul_apply,measure_univ,smul_eq_mul,mul_one,
      ENNReal.toReal_ofReal hβ.le]
  · filter_upwards [hk.sub,hu] with i hi ht using ht.trans hi

theorem split_picked (h : Cloud atTop Q R μ C α B) (hs : ∀ᶠ i in atTop, S i ⊆ R i)
    (hb : Portion Q (fun n => (S n).card) β) (hβ : 0<β) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ℂ), StrictMono φ ∧ IsFiniteMeasure ν ∧ ν ≤ μ ∧
      ν.real Set.univ=β ∧ Cloud atTop (Q ∘ φ) (S ∘ φ) ν C α B ∧
      Cloud atTop (Q ∘ φ) (fun i => (R ∘ φ) i \ (S ∘ φ) i) (μ-ν) C α B := by
  obtain ⟨φ,ν,hφ,hν,hl,hm,hk⟩ := picked h hs hb hβ
  exact ⟨φ,ν,hφ,hν,hl,hm,hk,
    complement (along h hφ) (hφ.tendsto_atTop.eventually hs) hk⟩

end Canopy

end Directions
