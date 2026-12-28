module

public import Directions.Rigidity.Trace27OneRow

/-!
# Finding a successful row in each positive-measure intercept window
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

theorem failed_window_positive (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hj : MeasurableSet J) (hp : volume J ≠ 0) (hl : J ⊆ certified μ o H s)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hd : Disjoint X Y)
    (hf : ∀ᵐ t : ℝ,t ∈ J → ¬ OneTest L r X Y (row μ o H s t)) :
    0 < μ.real (stencil o s J X ∪ stencil o s J Y) := by
  have ha := (stencil_meas o s hj hx).union (stencil_meas o s hj hy)
  have hu := mass_accounts hh hb ha (union_subset (stencil_subset hl _) (stencil_subset hl _))
  refine lt_of_le_of_ne measureReal_nonneg ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => mass_pos _) hu.1).mp (hu.2.trans he.symm)
  apply hp
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hf,hz] with t h he ht
  exact h ht (target_zero ht hx hy hd L r he)

theorem failed_window_cost (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hj : MeasurableSet J) (hl : J ⊆ certified μ o H s)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hdj : Disjoint X Y)
    (hr : 0 ≤ r) (hf : Fraction μ f) (hu : f ≤ᵐ[μ] mark (stencil o s J X ∪ stencil o s J Y))
    (hp : Projects (μ.restrict (stencil o s J X ∪ stencil o s J Y))
      (projection s) f (fun _ => r))
    (hw : ∀ᵐ t : ℝ,t ∈ J → ¬ OneTest L r X Y (row μ o H s t)) :
    cutBudget μ (rowPair μ C R) L r (stencil o s J X) (stencil o s J Y) ≤
      cutCost (rowPair μ C R) f (fun _ => 1) (mark (stencil o s J X ∪ stencil o s J Y)) := by
  have hs := stencil_meas o s hj hx
  have ht := stencil_meas o s hj hy
  have ha := hs.union ht
  apply (budget_accounts hh hb hd he hs ht
    (union_subset (stencil_subset hl _) (stencil_subset hl _)) L r).mono
      (spent_accounts hh hb hd he hf ha)
  filter_upwards [hw,row_box hh hb s,
    part_mono hh hb s hf.measurable (fraction_mark (μ := μ) ha).measurable hu,
    exact_proportion hh hb ha hf hu hr hp] with t w b u p
  exact row_unaffordable hx hy hdj b u p w

theorem successful_row (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hj : MeasurableSet J) (hp : volume J ≠ 0) (hl : J ⊆ certified μ o H s)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) (hdj : Disjoint X Y)
    (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hc : ProportionalCut μ s (rowPair μ C R) L r (stencil o s J X) (stencil o s J Y)) :
    ∃ t ∈ J, InBox (row μ o H s t) H ∧ OneTest (L+ε) r X Y (row μ o H s t) := by
  by_contra! hf
  have hw : ∀ᵐ t : ℝ,t ∈ J → ¬ OneTest (L+ε) r X Y (row μ o H s t) :=
    (row_box hh hb s).mono fun t ht hj' => hf t hj' ht
  have ha := failed_window_positive hh hb hj hp hl hx hy hdj hw
  have hδ := mul_pos (mul_pos hr ha) hε
  obtain ⟨f,hf',hu,hp',hb'⟩ := hc _ (half_pos hδ)
  have hu' := failed_window_cost hh hb hd he hj hl hx hy hdj hr.le hf' hu hp' hw
  unfold cutBudget at hb' hu'
  linarith only [hδ,hb',hu']

end LayerBridge

end Trace
end Directions
