module

public import Directions.Reduction.HarmonicViewCircle

/-!
# Determination of circle measures by mixed moments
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

def Preserves (μ ν : Measure ℂ) (f : test) :=
  ∀ g : test, Agree μ ν g → Agree μ ν (f*g)

theorem preserves_const (μ ν : Measure ℂ) (a : ℂ) :
    Preserves μ ν (ContinuousMap.const _ a) := by
  intro f h m n
  rw [mul_assoc,readout_const,readout_const,h m n]

theorem preserves_coord (μ ν : Measure ℂ) : Preserves μ ν coord := by
  intro f h m n
  rw [show coord * f * poly m n = f * poly (m+1) n by unfold poly;ring]
  exact h _ _

theorem preserves_star (μ ν : Measure ℂ) : Preserves μ ν (star coord) := by
  intro f h m n
  rw [show star coord * f * poly m n = f * poly m (n+1) by unfold poly;ring]
  exact h _ _

theorem Preserves.mul {f g : test} (hf : Preserves μ ν f) (hg : Preserves μ ν g) :
    Preserves μ ν (f*g) := by
  intro a h
  rw [mul_assoc]
  exact hf _ (hg _ h)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Preserves.add {f g : test} (hf : Preserves μ ν f) (hg : Preserves μ ν g) :
    Preserves μ ν (f+g) := by
  intro a h m n
  rw [add_mul,add_mul,readout_add,readout_add,hf a h m n,hg a h m n]

theorem preserves_limit {f : test} (h : ∃ᶠ g in 𝓝 f, Preserves μ ν g) :
    Preserves μ ν f := by
  intro a ha m n
  have hc : Continuous (fun g : test => g * a * poly m n) := by fun_prop
  exact (isClosed_eq ((readout_cont μ).comp hc) ((readout_cont ν).comp hc)).mem_of_frequently_of_tendsto
    (h.mono fun _ hg => hg _ ha m n) tendsto_id

theorem preserves_all (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : test) : Preserves μ ν f := by
  have : CompactSpace ↥ringSet := isCompact_iff_compactSpace.mp (isCompact_sphere ..)
  exact ContinuousMap.induction_on_of_compact (p:=Preserves μ ν) (preserves_const μ ν)
    (preserves_coord μ ν) (preserves_star μ ν) (fun _ _ => Preserves.add)
    (fun _ _ => Preserves.mul) (fun _ => preserves_limit) f

theorem agree_all (h : Agree μ ν 1) (f : test) : readout μ f = readout ν f := by
  simpa only [poly,pow_zero,mul_one] using preserves_all μ ν f 1 h 0 0

end HarmonicView

end Directions
