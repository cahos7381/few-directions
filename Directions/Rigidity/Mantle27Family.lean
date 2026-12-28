module

public import Directions.Rigidity.Mantle27External

/-!
# Universal countable holomorphic fields for real projection optimizers
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {ν σ τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    {R M T L ε : ℝ} {f r V ρ H : ℝ → ℝ} {N : Set ℝ}

/-- Maximality among all densities between zero and one, of the prescribed mass. -/
def Maximizes (ν : Measure ℝ) (v f : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Fraction ν g → (∫ x, g x ∂ν) = (∫ x, f x ∂ν) →
    objective ν logPair v g ≤ objective ν logPair v f

theorem Maximizes.transfer {v : ℝ → ℝ} (hm : Maximizes ν v f) (hf : Fraction ν f)
    (z : ℝ → ℝ) (hz : Transfer ν f (fun x => 1-f x) z) :
    objective ν logPair v (fun x => f x + z x) ≤ objective ν logPair v f := by
  apply hm
  · refine ⟨hf.measurable.add hz.1,?_⟩
    filter_upwards [hz.2.2.1] with x hx
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [integral_add hf.integrable hz.2.1,hz.2.2.2,add_zero]

theorem field_optimizer_estimate
    (hR : 0 < R) (ht : T < R) (hb : ∀ᵐ x ∂ν, |x| ≤ T)
    (hk : LogBound ν L)
    (hρ : Measurable ρ) (hn : 0 ≤ᵐ[volume] ρ)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ)
    (hr : Fraction ν r) (hdata : FieldData R M H τ N) (hv : Fits R ν τ r V H)
    {p : Polynomial ℝ} (hd : Balanced (intervalCap R + τ) (fieldError p H N))
    (he : (∫ y, |fieldError p H N y| ∂(intervalCap R + τ)) ≤ 2*ε + 2*τ.real univ)
    (hf : Fraction ν f) (hm : (∫ x, f x ∂ν) = ∫ x, r x ∂ν)
    (hopt : Maximizes ν (externalField R p V) f) :
    (∫ x, |f x - r x| ∂ν) ≤ ε + 2 * σ.real univ + τ.real univ := by
  obtain ⟨h₀,C,h₁⟩ := hv.external p ht hb
  have h₂ := Integrable.of_bound h₀.aestronglyMeasurable C h₁
  have hz : ∀ x : ℝ, HasDerivAt (fun _ => (0:ℝ)) 0 x := fun x => hasDerivAt_const x _
  have h := log_optimum_variation hk.joint h₂ hf hr hm hb (hopt.transfer hf)
    (hk.marginal hf h₁) hρ hn hν hd (e₁ := fun _ => 0) (e₂ := fun _ => 0)
      hz hz continuous_const (integrable_zero _ _ _) (integrable_zero _ _ _)
      (hv.error hdata p hR.le)
  simp only [norm_zero,integral_zero,mul_zero,add_zero] at h
  apply (mul_le_mul_iff_right₀ (mul_pos zero_lt_two profileMass_pos)).mp
  linarith only [h,mul_le_mul_of_nonneg_left he profileMass_pos.le]

/-- Fixing only the disk and field mass yields one countable family of symmetric
holomorphic external fields for *all* reference caps, all slopes, all target
fractions, and all accuracies. Each selected field works for every optimizer of
the prescribed mass. -/
theorem countable_projection_family (hR : 0 < R) (M : ℝ) :
    ∃ S : Set (Polynomial ℝ), S.Countable ∧
      (∀ p ∈ S, DiskField R (polyField R p)) ∧
      ∀ (ν σ τ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure τ]
        (T L : ℝ) (ρ r V H : ℝ → ℝ) (N : Set ℝ),
        T < R → (∀ᵐ x ∂ν, |x| ≤ T) → LogBound ν L →
        Measurable ρ → 0 ≤ᵐ[volume] ρ →
        ν = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) + σ →
        Fraction ν r → FieldData R M H τ N → Fits R ν τ r V H →
        ∀ ε : ℝ, 0 < ε →
          ∃ p ∈ S, ∀ f : ℝ → ℝ, Fraction ν f →
            (∫ x, f x ∂ν) = (∫ x, r x ∂ν) →
            Maximizes ν (externalField R p V) f →
            (∫ x, |f x - r x| ∂ν) ≤ ε + 2 * σ.real univ + τ.real univ := by
  obtain ⟨S,hs,ha⟩ := countable_field_errors hR M
  refine ⟨S,hs,fun p _ => polyField_disk R p,?_⟩
  intro ν σ τ _ _ _ T L ρ r V H N ht hb hk hρ hn hν hr hdata hv ε hε
  obtain ⟨p,hp,hd,he⟩ := ha H τ N hdata ε hε
  exact ⟨p,hp,fun _ hf hm hopt =>
    field_optimizer_estimate hR ht hb hk hρ hn hν hr hdata hv hd he hf hm hopt⟩

end Directions.Mantle
