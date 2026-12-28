module

public import Directions.Rigidity.Mantle27AngleLimit

/-!
# Angular densities of masked pairs and the same-side charge
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
  {t : ℕ → ℝ}

variable {S T : Set ℂ}

def markedEdges (S T : Set ℂ) : Set (ℂ × ℂ) :=
  (S ×ˢ T) ∩ {p | p.1.re ≠ p.2.re}

theorem measurable_markedEdges (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet (markedEdges S T) := by
  have hm : MeasurableSet {p : ℂ × ℂ | p.1.re = p.2.re} := by
    apply measurableSet_eq_fun <;> fun_prop
  exact (hS.prod hT).inter hm.compl

def slopePair (μ : Measure ℂ) (S T : Set ℂ) : Measure ℝ :=
  ((μ.prod μ).restrict (markedEdges S T)).map (Function.uncurry rawDirection)

instance : IsFiniteMeasure (slopePair μ S T) := by unfold slopePair; infer_instance

theorem slopePair_mean (hS : MeasurableSet S) (hT : MeasurableSet T) (s a : ℝ) :
    boxMean (slopePair μ S T) s a = interact μ (boxEdge s a) (mark S) (mark T) := by
  have hm : Measurable (Function.uncurry rawDirection) := by
    unfold Function.uncurry rawDirection
    fun_prop
  rw [← boxMean_integral,slopePair,integral_map hm.aemeasurable
    (boxKernel_test _ _).aestronglyMeasurable,← integral_indicator (measurable_markedEdges hS hT)]
  apply integral_congr_ae
  apply ae_of_all
  rintro ⟨p,q⟩
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ T <;> by_cases hr : p.re = q.re <;>
    simp [pair,mark,markedEdges,boxEdge,eyeKernel,hp,hq,hr]

theorem AngularData.slopeDensity (h : AngularData μ s C 𝒜 R)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    BoxData (slopePair μ S T) s (rowPair μ C R (mark S) (mark T)) := by
  apply BoxData.of_limit
  exact (h.pair (fraction_mark hS) (fraction_mark hT)).2.congr
    (fun _ => (slopePair_mean hS hT _ _).symm)

def sameCharge (μ : Measure ℂ) (S T : Set ℂ) : Measure ℝ :=
  Real.toNNReal (1/2) • (slopePair μ S S + slopePair μ T T)

instance : IsFiniteMeasure (sameCharge μ S T) := by unfold sameCharge; infer_instance

theorem boxData_sum {σ τ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    {a b L : ℝ} (hσ : BoxData σ s a) (hτ : BoxData τ s b) (hL : 0 ≤ L) :
    BoxData (Real.toNNReal L • (σ+τ)) s (L*(a+b)) := by
  apply BoxData.of_limit
  apply ((hσ.limit.add hτ.limit).const_mul L).congr'
  refine Eventually.of_forall fun r => ?_
  dsimp only [boxMean]
  rw [measureReal_def (μ := Real.toNNReal L • (σ+τ)),Measure.coe_nnreal_smul_apply,
    ENNReal.toReal_mul,ENNReal.coe_toReal,Real.coe_toNNReal _ hL,← measureReal_def,
    measureReal_add_apply]
  ring

theorem AngularData.same (h : AngularData μ s C 𝒜 R)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    BoxData (sameCharge μ S T) s
      ((1/2)*(rowPair μ C R (mark S) (mark S)+rowPair μ C R (mark T) (mark T))) :=
  boxData_sum (h.slopeDensity hS hS) (h.slopeDensity hT hT) (by norm_num)

end Directions.Mantle
