module

public import Directions.Rigidity.Mantle27PushField

/-!
# Transferring a maximizer and imposing an exact fibre proportion
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]

theorem real_surface (hp : PointLaw μ b) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hc : Continuous F)
    (hi : Integrable (Function.uncurry (logDistance (project s))) (μ.prod μ)) :
    Surface μ (logDistance (project s)) (mark A) (mark D) (externalAt F s) := by
  refine ⟨hi,fun x y => ?_,fraction_mark hA,fraction_mark hD,?_⟩
  · rw [logDistance,logDistance,norm_sub_rev]
  have h : Continuous (externalAt F s) :=
    Complex.continuous_re.comp (hc.comp (chart_continuous _))
  exact compact_test_integrable measurable_id (isCompact_closedBall 0 b)
    (hp.bounded.mono fun _ hx => by simpa) ⟨externalAt F s,h⟩

theorem Projects.push_max (hf : Projects (μ.restrict A) (realCoord s) f u)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (ha : A ⊆ D)
    (hcap : Capped μ (mark A) b f) (hu : Fraction (coordMask μ s A) u)
    (hs : Surface μ (logDistance (project s)) (mark A) (mark D) (externalAt F s))
    (hh : LogBound (coordMask μ s D) L) (hF : FieldFit μ s A F R p)
    (hmax : projectedScore μ (mark A) (mark D) F s f =
      bestChart μ (mark A) (mark D) b F s) :
    Maximizes (coordMask μ s A)
      (externalField R p (background (coordMask μ s (D \ A)) (coordMask μ s A))) u := by
  intro v hv he
  have hπ := (realCoord_continuous s).measurable
  have hy : Projects (μ.restrict A) (realCoord s) (fun x => v (realCoord s x)) v :=
    projects_pull hv hπ
  have hy' := hy.extend hA
  have hc := hy.capped hA (hv.pull hπ)
  have hm : (∫ y, v y ∂(μ.restrict A).map (realCoord s)) = b :=
    he.trans (hf.mass.symm.trans (hcap.restrict_mass hA))
  rw [hm] at hc
  rw [← hf.push_score hA hD ha hcap hu hs.kernel hh hF,
    ← hy'.push_score hA hD ha hc hv hs.kernel hh hF,hmax]
  exact hs.best_le hc

theorem Projects.adjust_supported (hf : Projects (μ.restrict A) (realCoord s) f u)
    (hA : MeasurableSet A) (hcap : Capped μ (mark A) b f)
    (hu : Fraction (coordMask μ s A) u) (hv : Fraction (coordMask μ s A) v) :
    ∃ g, Fraction μ g ∧ g ≤ᵐ[μ] mark A ∧ Projects (μ.restrict A) (realCoord s) g v ∧
      (∫ x, |g x-f x| ∂μ) = ∫ y, |u y-v y| ∂coordMask μ s A := by
  obtain ⟨w,hw,he,hc⟩ := hf.adjust_exactly (realCoord_continuous s).measurable
    (hcap.fraction.restrict A) hu hv
  refine ⟨A.indicator w,hw.extend hA,hw.extend_le hA,he.extend hA,?_⟩
  apply Eq.trans _ hc
  rw [← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [hcap.supported] with x hx
  by_cases hm : x ∈ A
  · simp [hm]
  simp [hm] at hx
  simp [hm,hx]

end Directions.Mantle
