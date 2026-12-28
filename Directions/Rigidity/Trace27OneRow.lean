module

public import Directions.Rigidity.Trace27RowBudget

/-!
# A single successful row supplies the desired submeasure
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

def OneTest (L r : ℝ) (X Y : Set ℝ) (γ : Measure ℝ) : Prop :=
  PassAt L γ (γ.restrict X) (γ.restrict Y)
    (r * (mass (γ.restrict X) + mass (γ.restrict Y)))

theorem target_zero (ht : t ∈ J) (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (hd : Disjoint X Y) (L r : ℝ)
    (hz : mass (part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t) = 0) :
    OneTest L r X Y (row μ o H s t) := by
  rw [part_union μ o H s ht hx hy hd,mass_add] at hz
  rw [OneTest,hz,mul_zero]
  exact pass_zero _ _ _ _

theorem target_achieved (ht : t ∈ J) (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (hd : Disjoint X Y) (hb : InBox (row μ o H s t) H)
    (hl : part μ o H s f t ≤ part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t)
    (hm : mass (part μ o H s f t) =
      r * mass (part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t))
    (hc : spent μ o H s f (stencil o s J X ∪ stencil o s J Y) t ≤
      budget μ o H s L r (stencil o s J X) (stencil o s J Y) t) :
    OneTest L r X Y (row μ o H s t) := by
  have he := part_union μ o H s ht hx hy hd
  rw [he] at hl
  rw [he,mass_add] at hm
  have := isFiniteMeasure_of_le _ hl
  refine ⟨part μ o H s f t,hl,hm,?_⟩
  have hu := (hb.restrict X).plus (hb.restrict Y)
  rw [energy_difference (hu.mono hl) hu hl]
  simp only [spent,budget,charge,part_one,he,part_stencil μ o H s ht hx,
    part_stencil μ o H s ht hy,mass_add] at hc
  linarith only [hc]

theorem row_unaffordable (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (hd : Disjoint X Y) (hb : InBox (row μ o H s t) H)
    (hl : part μ o H s f t ≤ part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t)
    (hm : mass (part μ o H s f t) =
      r * mass (part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t))
    (hf : t ∈ J → ¬ OneTest L r X Y (row μ o H s t)) :
    budget μ o H s L r (stencil o s J X) (stencil o s J Y) t ≤
      spent μ o H s f (stencil o s J X ∪ stencil o s J Y) t := by
  by_cases ht : t ∈ J
  · exact le_of_not_ge fun h => hf ht (target_achieved ht hx hy hd hb hl hm h)
  rw [budget_outside μ o H s L r ht]
  have he := part_union_outside μ o H s ht X Y
  have : IsFiniteMeasure (part μ o H s (mark (stencil o s J X ∪ stencil o s J Y)) t) := by
    rw [he]; infer_instance
  apply spent_nonneg hl
  rw [he]
  simp [InBox]

end LayerBridge

end Trace
end Directions
