module

public import Directions.Rigidity.Mantle27Compare

/-!
# Dominated convergence on a dense class of angular tests
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ} {C : ℝ}
  {K : X → X → ℝ} {Q : ℕ → X → X → ℝ}

theorem RowBound.toStrong (hr : ∀ n, RowBound μ (Q n) C) (hf : Fraction μ f)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => potential μ (Q n) f x) atTop (𝓝 (g x))) :
    StrongTests μ (fun n => potential μ (Q n) f) g := by
  have hi (n) := integrable_potential (hr n).integrable hf.box
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht
  have hb (n) : ∀ᵐ x ∂μ, ‖potential μ (Q n) f x‖ ≤ C := by
    filter_upwards [(hr n).potential_bound hf] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have hg : Integrable g μ := by
    apply Integrable.of_bound hm C
    filter_upwards [ht,ae_all_iff.mpr hb] with x hx hh
    exact le_of_tendsto hx.norm (Eventually.of_forall hh)
  refine ⟨hi,hg,?_⟩
  have hu : Tendsto (fun n => ∫ x, ‖potential μ (Q n) f x - g x‖ ∂μ)
      atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => C+‖g x‖) (Eventually.of_forall fun n =>
        ((hi n).sub' hg).norm.aestronglyMeasurable)
      ?_ ((integrable_const C).add hg.norm) ?_
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [hb n] with x hx
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add_left hx _)
    exact ht.mono fun _ hx => tendsto_iff_norm_sub_tendsto_zero.mp hx
  simpa using hu

def markedDensity (ν : Measure ℂ) (s : ℝ) (S : Set ℂ) (p : ℂ) :=
  limUnder (𝓝[>] (0:ℝ)) (boxMean (seen ν S p) s)

structure GoodView (ν : Measure ℂ) (s C : ℝ) (𝒜 : Set (Set ℂ)) : Prop where
  dense : ν.MeasureDense 𝒜
  bounded : ∀ h : ℝ, 0 < h →
    RowBound ν (edgeKernel s h) C ∧ RowBound ν (boxEdge s h) C
  differentiates : ∀ S ∈ 𝒜, ∀ᵐ p ∂ν, ∃ L, BoxData (seen ν S p) s L

variable {ν : Measure ℂ} [IsFiniteMeasure ν] {s : ℝ} {𝒜 : Set (Set ℂ)}
  {t : ℕ → ℝ}

theorem GoodView.limits (hv : GoodView ν s C 𝒜) (hp : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝[>] 0)) :
    RowLimits ν (edgeKernel s ∘ t) C 𝒜 (markedDensity ν s) ∧
      RowLimits ν (boxEdge s ∘ t) C 𝒜 (markedDensity ν s) := by
  have hr (n : ℕ) := (hv.bounded _ (hp n)).1
  have hr' (n : ℕ) := (hv.bounded _ (hp n)).2
  refine ⟨⟨hr,hv.dense,?_⟩,⟨hr',hv.dense,?_⟩⟩
  · intro S hS
    have hm := hv.dense.measurable S hS
    apply RowBound.toStrong hr (fraction_mark hm)
    filter_upwards [hv.differentiates S hS] with p h
    obtain ⟨L,hL⟩ := h
    simp only [markedDensity,hL.limit.limUnder_eq,edgeKernel_value _ _ hm]
    exact hL.kernel_limit.comp ht
  intro S hS
  have hm := hv.dense.measurable S hS
  apply RowBound.toStrong hr' (fraction_mark hm)
  filter_upwards [hv.differentiates S hS] with p h
  obtain ⟨L,hL⟩ := h
  simp only [markedDensity,hL.limit.limUnder_eq,boxEdge_value _ _ hm]
  exact hL.limit.comp ht

end Directions.Mantle
