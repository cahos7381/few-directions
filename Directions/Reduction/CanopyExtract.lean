module

public import Directions.Reduction.JamisonCommonCenter

/-!
# Taking subsequences and complements with a common ambient normalization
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


def Portion (Q : ℕ → Finset ℂ) (b : ℕ → ℕ) (β : ℝ) :=
  Tendsto (fun i => (b i:ℝ)/(Q i).card) atTop (𝓝 β)

theorem Portion.along (h : Portion Q b β) (hφ : StrictMono φ) :
    Portion (Q ∘ φ) (b ∘ φ) β :=
  h.comp hφ.tendsto_atTop

theorem Portion.transfer {c : ℕ → ℕ} (h : Portion Q b β)
    (he : ∀ᶠ i in atTop, c i=b i) : Portion Q c β :=
  h.congr' (he.mono fun _ hi => by simp only [hi])

theorem along (h : Cloud atTop Q R μ C α B) (hφ : StrictMono φ) :
    Cloud atTop (Q ∘ φ) (R ∘ φ) μ C α B :=
  ⟨h.pos,h.exponent,h.size.comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually h.sub,
   h.count.along hφ.tendsto_atTop,hφ.tendsto_atTop.eventually h.bound,
   h.compact,fun f hf => (h.weak f hf).comp hφ.tendsto_atTop⟩

theorem line_along (h : DirectionLaw Q Λ) (hφ : StrictMono φ) :
    DirectionLaw (Q ∘ φ) Λ :=
  ⟨h.finite,h.unit,h.mass,h.ratio.comp hφ.tendsto_atTop,
    fun f hf => (h.weak f hf).comp hφ.tendsto_atTop⟩

theorem weight (h : Cloud atTop Q R μ C α B) :
    Portion Q (fun n => (R n).card) (μ.real Set.univ) := by
  simpa [Frost.average,Portion] using h.weak (fun _ => 1) continuous_const

theorem Portion.mass (hb : Portion Q b β) (h : Cloud atTop Q R μ C α B)
    (he : ∀ᶠ i in atTop, (R i).card=b i) :
    μ.real Set.univ = β :=
  tendsto_nhds_unique (weight h) (hb.transfer he)

theorem Portion.pos (hb : Portion Q b β) (hβ : 0<β) : ∀ᶠ i in atTop, 0<b i := by
  filter_upwards [hb.eventually (lt_mem_nhds hβ)] with i hi
  by_contra! hz
  have : b i=0 := by omega
  simp [this] at hi

theorem averages [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Cloud atTop Q R μ C α B) (hs : ∀ᶠ i in atTop, S i ⊆ R i)
    (hw : ∀ f : ℂ → ℝ, Continuous f →
      Tendsto (fun i => Frost.average (Q i).card (S i) f) atTop (𝓝 (∫ x, f x ∂ν))) :
    ν ≤ μ := by
  apply tests_dominate
  intro f hf
  apply le_of_tendsto_of_tendsto (hw f hf.1) (h.weak f hf.1)
  filter_upwards [hs] with i hi
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg hi fun x _ _ => (hf.2 x).1

theorem complement [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Cloud atTop Q R μ C α B) (hs : ∀ᶠ i in atTop, S i ⊆ R i)
    (k : Cloud atTop Q S ν C α B) :
    Cloud atTop Q (fun i => R i \ S i) (μ-ν) C α B := by
  have hn := averages h hs k.weak
  have : IsFiniteMeasure (μ-ν) := isFiniteMeasure_of_le _ Measure.sub_le
  have hh := (ae_mono (Measure.sub_le (μ:=μ) (ν:=ν))) h.compact
  refine ⟨h.pos,h.exponent,h.size,h.sub.mono fun i hi => sdiff_subset.trans hi,
    h.count,h.bound,hh,fun f hf => ?_⟩
  have hi : (∫ x, f x ∂(μ-ν)) = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
    apply eq_sub_iff_add_eq.mpr
    rw [← integral_add_measure (continuous_integrable hh hf)
      (continuous_integrable k.compact hf),Measure.sub_add_cancel_of_le hn]
  rw [hi]
  apply ((h.weak f hf).sub (k.weak f hf)).congr'
  filter_upwards [hs] with i hi
  rw [Frost.average,Frost.average,Frost.average,sum_sdiff_eq_sub hi,sub_div]

end Canopy

end Directions
