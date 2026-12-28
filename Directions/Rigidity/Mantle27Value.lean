module

public import Directions.Rigidity.Mantle27HeightTrace

/-!
# Normalized potential of the maximal energy and its exact real trace
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Metric Real
open scoped ComplexConjugate
variable {W V U : Set ℝ} {H : ℝ → ℝ → ℝ} {G : ℂ → ℝ}
  {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {C T x h t : ℝ}

/-- H is extended to heights outside the chart in an arbitrary measurable
way. The signed determinant and H only use the indicated chart. -/
def heightValue (μ : Measure ℝ) (H : ℝ → ℝ → ℝ) (z : ℂ) :=
  (H z.re |z.im| + rayPotential μ z.re |z.im|)/π

theorem heightValue_symmetric (μ : Measure ℝ) (H : ℝ → ℝ → ℝ) (z : ℂ) :
    heightValue μ H (conj z) = heightValue μ H z := by simp [heightValue]

theorem heightValue_at (μ : Measure ℝ) (H : ℝ → ℝ → ℝ) (x : ℝ) (hh : 0 ≤ h) :
    heightValue μ H (liftZ x h) = (H x h + rayPotential μ x h)/π := by
  simp [heightValue,liftZ,abs_of_nonneg hh]

theorem heightValue_measurable (μ : Measure ℝ) [SFinite μ]
    (hm : Measurable (Function.uncurry H)) : Measurable (heightValue μ H) := by
  have hp : Measurable (Function.uncurry
      (fun z : ℂ => rayLog z.re |z.im|)) := by
    unfold Function.uncurry rayLog liftZ
    fun_prop
  exact ((hm.comp (Complex.continuous_re.measurable.prodMk
    Complex.continuous_im.abs.measurable)).add
    (hp.stronglyMeasurable.integral_prod_right.measurable)).div_const _

theorem heightValue_identity (hW : ∀ᵐ x : ℝ, x ∈ V → x ∈ W) :
    ChartEq (heightValue μ H) μ (realTrace μ H W) (heightLoss H W) V T := by
  filter_upwards [hW,boxData_ae μ] with x hw hd hx h hh
  rw [heightValue_at μ H x hh.1.le,realTrace,heightLoss,indicator_of_mem (hw hx),
    indicator_of_mem (hw hx),eq_add_of_sub_eq (hd.ray_diff hh.1)]
  have hp : 0 < h := hh.1
  field_simp
  ring

theorem HeightBounds.heightValue_trace (hb : HeightBounds H ν W C T)
    (hW : ∀ᵐ x : ℝ, x ∈ V → x ∈ W) :
    ∀ᵐ x : ℝ, x ∈ V →
      Tendsto (fun h => heightValue μ H (liftZ x h)) (𝓝[>] 0) (𝓝 (realTrace μ H W x)) := by
  filter_upwards [hW,slopeMean_ae ν,ray_trace_ae μ] with x hw hn hm hx
  rw [realTrace,indicator_of_mem (hw hx)]
  apply (((hb.trace hn (hw hx)).add hm).div_const π).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (heightValue_at μ H x (le_of_lt hh)).symm

theorem HeightBounds.normal (hb : HeightBounds H ν W C T)
    (hm : Measurable (Function.uncurry H))
    (hW : ∀ᵐ x : ℝ, x ∈ V → x ∈ W) (hmarg : ∀ x ∈ U, closedBall x T ⊆ V)
    (hp : ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) T, Pencil (heightValue μ H) x t) :
    NormalData (heightValue μ H) μ (realTrace μ H W) (heightLoss H W) U V T := by
  refine ⟨hb.positive,hmarg,heightValue_measurable μ hm,heightValue_symmetric μ H,?_,
    heightValue_identity hW,hb.heightLoss_error,hp⟩
  exact (hb.heightValue_trace hW).mono fun x hx hu =>
    hx (hmarg x hu (mem_closedBall_self hb.positive.le))

/-- Select small heights where the loss in the maximal energy is controlled
by the density of the charged slopes μ. No subharmonic compactness or Riesz
decomposition is used. -/
theorem HeightBounds.select (hb : HeightBounds H ν W C T)
    (hm : Measurable (Function.uncurry H)) (hw : MeasurableSet W)
    (hW : ∀ᵐ x : ℝ, x ∈ V → x ∈ W) (hsub : W ⊆ V) (hv : IsCompact V)
    (hu : IsOpen U) (hmarg : ∀ x ∈ U, closedBall x T ⊆ V)
    (hp : ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) T, Pencil (heightValue μ H) x t) :
    ∀ᵐ x : ℝ, x ∈ U → ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
      ∀ n, 0 < h n ∧ (H x 0 - H x (h n))/(π*h n) <
        (μ.rnDeriv volume x).toReal + 1/((n:ℝ)+1) := by
  have huv : U ⊆ V := fun x hx => hmarg _ hx (mem_closedBall_self hb.positive.le)
  have h₀ : volume U ≠ ⊤ := ne_top_of_le_ne_top hv.measure_lt_top.ne (measure_mono huv)
  have he := (hb.normal hm hW hmarg hp).select hu h₀ (hb.realTrace_measurable hw μ)
    (hb.realTrace_int hw hv hsub μ) (fun _ hh => hb.heightLoss_measurable hw hh)
    (fun _ _ => hb.heightLoss_continuous _)
  filter_upwards [he,hW] with x hx hx' hux
  obtain ⟨h,ht,hh⟩ := hx hux
  exact ⟨h,ht,fun n => by simpa only [heightLoss,indicator_of_mem (hx' (huv hux))] using hh n⟩

end Directions.Mantle
