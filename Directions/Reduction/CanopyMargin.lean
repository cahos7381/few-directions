module

public import Directions.Reduction.CanopySmall

/-!
# Near-maximal field values survive removal of a small portion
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


variable {F : ℂ → ℝ} {ε M c : ℝ}

theorem keeps_near [IsFiniteMeasure μ] (hx : x∈live μ)
    (hf : Continuous F) (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ {ν : Measure ℂ}, ν ≤ μ → ν.real Set.univ < δ →
      ∃ y ∈ live (μ-ν), F x - ε < F y := by
  obtain ⟨r,hr,ht⟩ := Metric.continuous_iff.mp hf x ε he
  let D := Metric.ball x r
  have hd : 0<μ.real D := ENNReal.toReal_pos (hx r hr).ne' (measure_ne_top μ D)
  refine ⟨_,hd,?_⟩
  intro ν hν hb
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  have hn : (μ-ν) D ≠ 0 := by
    intro hz
    have he' := congrArg (fun m : Measure ℂ => m D) (Measure.sub_add_cancel_of_le hν)
    change (μ-ν+ν) D = μ D at he'
    rw [add_apply,hz,zero_add] at he'
    have hu : ν.real D=μ.real D := congrArg ENNReal.toReal he'
    exact (hb.trans_le (hu.ge.trans (measureReal_mono (Set.subset_univ D)))).false
  by_contra! h
  apply hn
  refine measure_mono_null ?_ (ae_iff.mp (live_ae (μ-ν)))
  intro y hy hs
  have ha := ht y hy
  rw [Real.dist_eq] at ha
  linarith [abs_lt.mp ha,h y hs]

def value (ν : Measure ℂ) (v : ℂ) (F : ℂ → ℝ) :=
  energy ν ν v + ∫ x, F x ∂ν

variable [IsFiniteMeasure ν]

theorem value_eq (h : Cloud atTop Q R ν C α B) (hv : v.im≠0) (hf : Continuous F) :
    value ν v F = ∫ x, U ν v x + F x ∂ν := by
  rw [integral_add (continuous_integrable h.compact (h.continuous_at_view hv))
    (continuous_integrable h.compact hf)]
  rfl

theorem lower_score (h : Cloud atTop Q R ν C α B) (hv : v.im≠0) (hf : Continuous F)
    (hm : ∀ z∈live ν, M ≤ U ν v z + F z) :
    ν.real Set.univ*M ≤ value ν v F := by
  rw [value_eq h hv hf,← smul_eq_mul,← integral_const]
  exact integral_mono_ae (integrable_const _)
    (continuous_integrable h.compact ((h.continuous_at_view hv).add hf))
    ((live_ae ν).mono fun z hz => hm z hz)

theorem upper_score (h : Cloud atTop Q R ν C α B) (hv : v.im≠0) (hf : Continuous F)
    (hm : ∀ z : ℂ, ‖z‖≤B → U ν v z + F z ≤ M) :
    value ν v F ≤ ν.real Set.univ*M := by
  rw [value_eq h hv hf,← smul_eq_mul,← integral_const]
  exact integral_mono_ae (continuous_integrable h.compact ((h.continuous_at_view hv).add hf))
    (integrable_const _) (h.compact.mono fun z hz => hm z hz)

omit [IsFiniteMeasure ν] in
theorem near_score [IsFiniteMeasure μ] (h : Cloud atTop Q R μ C α B)
    (hv : v.im≠0) (hf : Continuous F) (hx : x ∈ live μ) (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧
      ∀ {P S : ℕ → Finset ℂ} {ν : Measure ℂ} [IsFiniteMeasure ν], ν ≤ μ →
        ν.real Set.univ < δ → Cloud atTop P S ν C α B →
        (∀ z∈live ν, ∀ y∈live (μ-ν), barrier ν v F z ≤ barrier ν v F y) →
        ν.real Set.univ*(F x - ε) ≤ value ν v F := by
  have he' : 0<ε/4 := by positivity
  obtain ⟨δ,hδ,hkeep⟩ := keeps_near hx hf he'
  obtain ⟨t,ht,hsmall⟩ := small_potential h.exponent C B hv he'
  refine ⟨min δ t, lt_min hδ ht, ?_⟩
  intro P S ν hν hl hn hk hcmp
  obtain ⟨y,hy,hf'⟩ := hkeep hl (lt_min_iff.mp hn).1
  have hU := hsmall hk (lt_min_iff.mp hn).2
  have hy' : ‖y‖≤B := live_subset continuous_norm (ae_mono Measure.sub_le h.compact) hy
  refine lower_score hk hv hf fun z hz => ?_
  have hz' : ‖z‖≤B := live_subset continuous_norm hk.compact hz
  have hu := hcmp z hz y hy
  unfold barrier at hu
  linarith only [hu,hf',abs_lt.mp (hU y hy'),abs_lt.mp (hU z hz')]

end Canopy

end Directions
