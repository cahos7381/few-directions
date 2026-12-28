module

public import Directions.Rigidity.Mantle27SweepLimit

/-!
# The tested mean inequality forces domination on each uniform level
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

open Metric
variable {U E : Set ℝ} {q : ℝ}

/-- Divide the trace by π before using this form of the estimate. The two
terms on each side correspond to a horizontal displacement and its reflection. -/
def SweepEstimate (ρ : Measure Ω) (u v : Ω → ℝ) (μ : Measure ℝ)
    (F φ : ℝ → ℝ) (E : Set ℝ) (q : ℝ) : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      q * ((∫ w, v w * massPush (volume.restrict E) φ t (u w) ∂ρ) +
           (∫ w, v w * massPush (volume.restrict E) φ t (-u w) ∂ρ)) ≤
      (∫ w, v w * kernelPush μ φ t (u w) (v w) ∂ρ) +
      (∫ w, v w * kernelPush μ φ t (-u w) (v w) ∂ρ) +
      (∫ w, horizontal F φ t (u w) ∂ρ) + e t

theorem SweepEstimate.compare (h : SweepEstimate ρ u v μ F φ E q)
    (hs : Sweep ρ u v) (hf : FlatTest φ K) (he : volume E ≠ ⊤)
    (hm : Measurable F) (hi : Integrable F) :
    q * (∫ x in E, φ x) ≤ ∫ x, φ x ∂μ := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by rwa [Measure.restrict_apply_univ,
    lt_top_iff_ne_top]⟩
  obtain ⟨e,he₀,hu⟩ := h
  have hl := ((hs.mean_mass (volume.restrict E) hf).add
    (hs.flip.mean_mass (volume.restrict E) hf)).const_mul q
  have hr := (((hs.mean_kernel μ hf).add (hs.flip.mean_kernel μ hf)).add
    (hs.mean_horizontal hf hm hi)).add he₀
  have hle := le_of_tendsto_of_tendsto hl hr hu
  apply (mul_le_mul_iff_right₀ hs.positive).mp
  linarith only [hle]

theorem ramp_lower (he : MeasurableSet E) (hE : volume E ≠ ⊤)
    {r R : ℝ} (hr : r < R) (s : ℝ) :
    volume.real (E ∩ closedBall s r) ≤ ∫ x in E, ramp s r R x := by
  have : IsFiniteMeasure (volume.restrict E) := ⟨by rwa [Measure.restrict_apply_univ,
    lt_top_iff_ne_top]⟩
  have hi : Integrable (ramp s r R) (volume.restrict E) :=
    (integrable_const (1:ℝ)).mono' (ramp_continuous _ _ _).aestronglyMeasurable
      (ae_of_all _ (ramp_norm hr s))
  have ht : ∫ x in E ∩ closedBall s r, ramp s r R x = volume.real (E ∩ closedBall s r) := by
    have h₀ := setIntegral_congr_fun (μ := volume) (s := E ∩ closedBall s r) (f := ramp s r R) (he.inter measurableSet_closedBall)
      (fun x hx => ramp_inner hr hx.2)
    rw [h₀,setIntegral_const,smul_eq_mul,mul_one]
  rw [← ht]
  exact setIntegral_mono_set hi (ae_of_all _ (ramp_nonneg hr s))
    (Eventually.of_forall fun _ hx => hx.1)

theorem ramp_upper (μ : Measure ℝ) [IsFiniteMeasure μ] {r R : ℝ} (hr : r < R) (s : ℝ) :
    (∫ x, ramp s r R x ∂μ) ≤ μ.real (closedBall s R) := by
  have he : ramp s r R = (closedBall s R).indicator (ramp s r R) := by
    ext x
    by_cases hx : x ∈ closedBall s R
    · exact (indicator_of_mem hx _).symm
    rw [indicator_of_notMem hx,ramp_outer hr hx]
  rw [he,integral_indicator measurableSet_closedBall]
  have hi : Integrable (ramp s r R) μ :=
    (integrable_const (1:ℝ)).mono' (ramp_continuous _ _ _).aestronglyMeasurable
      (ae_of_all _ (ramp_norm hr s))
  refine (integral_mono hi.integrableOn (integrable_const (1:ℝ)) (ramp_le_one hr s)).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one]

/-- Only piecewise linear tests strictly inside the chart are needed. -/
def SweepRule (ρ : Measure Ω) (u v : Ω → ℝ) (μ : Measure ℝ)
    (F : ℝ → ℝ) (U : Set ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ {E : Set ℝ} {q t : ℝ}, MeasurableSet E → E ⊆ U → 0 < q → 0 < t →
    (∀ s ∈ E, ∀ h ∈ Ioo (0:ℝ) t, q ≤ D s h) →
    ∀ s ∈ U, ∀ r R : ℝ, 0 < r → r < R → closedBall s R ⊆ U →
      SweepEstimate ρ u v μ F (ramp s r R) E q

theorem SweepRule.level {D : ℝ → ℝ → ℝ} (h : SweepRule ρ u v μ F U D)
    (hs : Sweep ρ u v) (hu : volume U ≠ ⊤) (hm : Measurable F) (hi : Integrable F) :
    LevelControl μ U D := by
  intro E q t he hsub hq ht hb s hsu r R hr hR hball
  have hE := ne_top_of_le_ne_top hu (measure_mono hsub)
  have hc := h he hsub hq ht hb s hsu r R hr hR hball
  exact (mul_le_mul_of_nonneg_left (ramp_lower he hE hR s) hq.le).trans
    ((hc.compare hs (ramp_test hR s) hE hm hi).trans (ramp_upper μ hR s))

end Directions.Mantle
