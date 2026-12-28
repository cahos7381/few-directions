module

public import Directions.Rigidity.BandGapProjectionShort

/-!
# Flat angle tangents give a uniform short projection bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}


def FlatGap (γ : Measure ℝ) (e d : ℝ) :=
  ∀ i : Bool, window γ e (2*d) ≤ 16 * (side γ e i d - side γ e i (d/2))

theorem flat_gap_window [IsFiniteMeasure γ] (hf : FlatGap γ e d)
    (he : |v-e| = d) (hd : 0 < d) :
    window γ e (2*d) ≤ 16 * window γ v (d/2) := by
  have haux (i : Bool) (h :
      halfInterval e i d ⊆ halfInterval e i (d/2) ∪ Set.Icc (v-d/2) (v+d/2)) :
      window γ e (2*d) ≤ 16 * window γ v (d/2) := by
    have hu := (measureReal_mono (μ:=γ) h).trans (measureReal_union_le _ _)
    have hh := hf i
    rw [side_eq,side_eq] at hh
    change _ ≤ 16 * γ.real (Set.Icc (v-d/2) (v+d/2))
    linarith
  rcases (abs_eq hd.le).mp he with h|h
  · refine haux true ?_
    intro x hx
    change e ≤ x ∧ x ≤ e+d at hx
    rcases le_or_gt x (e+d/2) with h₁|h₁
    · exact Or.inl ⟨hx.1,h₁⟩
    exact Or.inr ⟨by linarith,by linarith⟩
  refine haux false ?_
  intro x hx
  change e-d ≤ x ∧ x ≤ e at hx
  rcases le_or_gt (e-d/2) x with h₁|h₁
  · exact Or.inl ⟨h₁,hx.2⟩
  exact Or.inr ⟨by linarith,by linarith⟩

theorem partner_rows [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (ha : 0 < a) (hd : 0 < d) (he : |v-e| = d) (hf : FlatGap γ e d) :
    ShortRows μ (lineHeight v) (partnerRegion K a e 0) (a*d/4) (17*window γ v (d/2)) := by
  intro p hp
  obtain ⟨h₁,q,hq,hm,hh⟩ := partner_exact hp
  refine ((measureReal_mono (two_window_cover ha hd he hm hh)).trans
    (measureReal_union_le _ _)).trans ?_
  linarith [slope_window_bound (hv p h₁) v (d/2),slope_window_bound (hv q hq) e (2*d),
    flat_gap_window hf he hd]

end BandGap

end Directions
