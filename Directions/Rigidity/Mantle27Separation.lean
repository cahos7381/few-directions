module

public import Directions.Rigidity.Mantle27Best
public import Directions.Rigidity.Mantle27Value

/-!
# Separation of projected pairs in real and nonreal charts
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z : ℂ}

structure PointLaw (μ : Measure ℂ) (B : ℝ) : Prop where
  positive : 0 < B
  bounded : ∀ᵐ p ∂μ, ‖p‖ ≤ B
  distinct : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2
  log : Integrable (Function.uncurry (logDistance id)) (μ.prod μ)

theorem ae_distinct (μ : Measure ℂ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  apply ae_of_all
  intro p
  rw [ae_iff]
  simp

theorem chart_continuous (z : ℂ) : Continuous (project z) := by
  unfold project
  fun_prop

theorem chart_embeds (hz : z.im ≠ 0) : MeasurableEmbedding (project z) :=
  (chart_continuous z).measurableEmbedding (Plex.injective hz)

omit [IsFiniteMeasure μ] in
theorem PointLaw.nonreal (hp : PointLaw μ B) (hz : z.im ≠ 0) :
    ∀ᵐ p ∂μ.prod μ, project z p.1 ≠ project z p.2 :=
  hp.distinct.mono fun _ h => fun he => h (Plex.injective hz he)

theorem no_real_slope (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) :
    ∀ᵐ p ∂μ.prod μ, p.1.re ≠ p.2.re → s-rawDirection p.1 p.2 ≠ 0 := by
  have hm : MeasurableSet {a : ℂ × ℂ | a.1.re ≠ a.2.re → s-rawDirection a.1 a.2 ≠ 0} := by
    have h₁ : MeasurableSet {a : ℂ × ℂ | a.1.re = a.2.re} := by
      apply measurableSet_eq_fun <;> fun_prop
    have h₂ : MeasurableSet {a : ℂ × ℂ | s-rawDirection a.1 a.2 = 0} := by
      unfold rawDirection
      apply measurableSet_eq_fun <;> fun_prop
    simpa [Set.ofPred_or,Set.compl_ofPred,imp_iff_not_or] using h₁.union h₂.compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [hv] with p hp
  have he : ∀ᵐ d ∂seen μ univ p, s-d ≠ 0 := ae_mono hp hs.no_atom
  unfold seen at he
  have hx : MeasurableSet {d : ℝ | s-d ≠ 0} :=
    (measurableSet_eq_fun (measurable_const.sub measurable_id) measurable_const).compl
  rw [ae_map_iff (rawDirection_measurable p).aemeasurable hx,
    ae_restrict_iff' (sightline_measurable MeasurableSet.univ p)] at he
  exact he.mono fun _ h hn => h ⟨mem_univ _,hn⟩

theorem real_project_ne (hp : p ≠ q) (hd : p.re ≠ q.re → s-rawDirection p q ≠ 0) :
    project s p ≠ project s q := by
  rw [project_horizontal,project_horizontal]
  intro he
  have he' := Complex.ofReal_injective he
  by_cases h : p.re = q.re
  · rw [h] at he'
    exact hp (Complex.ext h (sub_right_inj.mp he'))
  apply hd h
  unfold rawDirection
  rw [sub_eq_zero,eq_div_iff (sub_ne_zero.mpr h)]
  linarith only [he']

theorem PointLaw.real (hp : PointLaw μ B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) :
    ∀ᵐ p ∂μ.prod μ, project s p.1 ≠ project s p.2 := by
  filter_upwards [hp.distinct,no_real_slope hv hs] with p h₁ h₂
  exact real_project_ne h₁ h₂

end Directions.Mantle
