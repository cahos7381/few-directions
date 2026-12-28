module

public import Directions.Rigidity.Mantle27Erase

/-!
# Deleting masks from a fixed countable measure-dense family
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {C : Set ℂ} {r : ℝ}
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ} {ε : ℝ}

open scoped symmDiff

theorem choose_error (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ K * δ ≤ ε := by
  have hp : 0 < |K|+1 := by positivity
  refine ⟨ε/(|K|+1),div_pos hε hp,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm K ε]
  exact mul_le_mul_of_nonneg_left ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) hε.le

theorem approximate_mask {𝒜 : Set (Set ℂ)} (hd : μ.MeasureDense 𝒜)
    (hA : MeasurableSet A) (he : 0 < ε) :
    ∃ T ∈ 𝒜, μ.real (A ∆ T) ≤ ε := by
  obtain ⟨T,hT,h⟩ := hd.approx A hA (measure_ne_top _ _) ε he
  exact ⟨T,hT,(ENNReal.toReal_lt_of_lt_ofReal h).le⟩

theorem proportional_of_retained {𝒜 : Set (Set ℂ)} (hd : μ.MeasureDense 𝒜)
    (h : AngularForm μ P L) (hz : IgnoresNull s P)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hr : r ∈ Icc (0:ℝ) 1)
    (hc : ∀ C ∈ 𝒜, RetainedCut μ s P L r (S \ C) (T \ C) Cᶜ) :
    ProportionalCut μ s P L r S T := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := choose_error (26*L) hε
  obtain ⟨C,hC,hm⟩ := approximate_mask hd (measurable_singularFibres μ s) hδ
  have h₀ := hd.measurable _ hC
  obtain ⟨g,hg,hg',hp,hh⟩ := (hc C hC).restore h hS hT h₀ hr hδ
    (erased_nullBound hm) (erased_cost h hz h₀ hm)
  exact ⟨g,hg,hg',hp,hh.trans (add_le_add_right he _)⟩

end Directions.Mantle
