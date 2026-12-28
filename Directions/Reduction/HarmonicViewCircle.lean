module

public import Directions.Reduction.HarmonicViewMoments
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Directions.Reduction.BandGapAngularTest

/-!
# Continuous tests and two-sided moments on the circle of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}

abbrev ringSet := Metric.sphere (0:ℂ) 1

def select (z : ℂ) : ringSet :=
  ⟨if z ∈ ringSet then z else 1, by split <;> simp_all [ringSet]⟩

theorem select_meas : Measurable select :=
  (Measurable.ite (show MeasurableSet ringSet from (isCompact_sphere ..).measurableSet)
    measurable_id measurable_const).subtype_mk

theorem select_value (hz : ‖z‖=1) : (select z : ℂ) = z := by simp [select,ringSet,hz]

abbrev test := C(↥ringSet,ℂ)

def coord : test := ContinuousMap.restrict ringSet (ContinuousMap.id ℂ)

def poly (m n : ℕ) : test := coord ^ m * (star coord) ^ n

def readout (μ : Measure ℂ) (f : test) := ∫ x, f (select x) ∂μ

def Agree (μ ν : Measure ℂ) (f : test) :=
  ∀ m n, readout μ (f * poly m n) = readout ν (f * poly m n)

theorem readout_int (μ : Measure ℂ) [IsFiniteMeasure μ] (f : test) :
    Integrable (fun x => f (select x)) μ := by
  have : CompactSpace ↥ringSet := isCompact_iff_compactSpace.mp (isCompact_sphere ..)
  exact (integrable_const ‖f‖).mono'
    (f.continuous.measurable.comp select_meas).aestronglyMeasurable
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

theorem readout_add (μ : Measure ℂ) [IsFiniteMeasure μ] (f g : test) :
    readout μ (f+g) = readout μ f + readout μ g :=
  integral_add (readout_int μ f) (readout_int μ g)

theorem readout_const (μ : Measure ℂ) (f : test) (a : ℂ) :
    readout μ (ContinuousMap.const _ a * f) = a * readout μ f :=
  integral_const_mul a (fun x => f (select x))

theorem readout_cont (μ : Measure ℂ) [IsFiniteMeasure μ] : Continuous (readout μ) := by
  have : CompactSpace ↥ringSet := isCompact_iff_compactSpace.mp (isCompact_sphere ..)
  refine continuous_iff_continuousAt.mpr fun f => ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun g : test => fun z => g (select z)) (fun _ => ‖f‖+1)
    (.of_forall fun g => (readout_int μ g).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖f‖<‖f‖+1 by linarith))] with g hg
    exact Eventually.of_forall fun _ => (g.norm_coe_le_norm _).trans hg.le
  · exact Eventually.of_forall fun _ => (continuous_eval_const _).tendsto _

end HarmonicView

end Directions
