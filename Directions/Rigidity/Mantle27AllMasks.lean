module

public import Directions.Rigidity.Mantle27BudgetMove

/-!
# From countable masks to every disjoint Borel pair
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
variable {S' T' : Set ℂ}

theorem ProportionalCut.transfer (hh : ProportionalCut μ s P L r S T)
    (h : AngularForm μ P L) (hr : r ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hs' : MeasurableSet S') (ht' : MeasurableSet T') (he : 0 < ε) :
    ∃ g, Fraction μ g ∧ g ≤ᵐ[μ] mark (S' ∪ T') ∧
      Projects (μ.restrict (S' ∪ T')) (realCoord s) g (fun _ => r) ∧
      cutCost P g (fun _ => 1) (mark (S' ∪ T')) ≤ cutBudget μ P L r S' T' +
        ε + 11*L*(μ.real (S ∆ S')+μ.real (T ∆ T')) := by
  obtain ⟨f,hf,hf',hu,hv⟩ := hh ε he
  have hA := hs.union ht
  have hD := hs'.union ht'
  obtain ⟨g,hg,hg',hp,hg₀⟩ := hu.move_mask hA hD hf hf' hr
  refine ⟨g,hg,hg',hp,?_⟩
  linarith only [h.move_bound hf hg hA hD hg₀,hv,h.budget_gap hr hs ht hs' ht',
    mul_le_mul_of_nonneg_left (union_mass_gap μ S T S' T') h.nonneg]

theorem disjoint_mass_gap (μ : Measure ℂ) [IsFiniteMeasure μ]
    (h : Disjoint S T) (A D : Set ℂ) :
    μ.real ((D \ A) ∆ T) ≤ μ.real (S ∆ A)+μ.real (T ∆ D) := by
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro x hx
  have hd : x ∈ S → x ∉ T := fun hx => Set.disjoint_left.mp h hx
  simp only [mem_symmDiff,mem_union,Set.mem_sdiff] at *
  tauto

theorem proportional_of_dense {𝒜 : Set (Set ℂ)} (hd : μ.MeasureDense 𝒜)
    (h : AngularForm μ P L) (hr : r ∈ Icc (0:ℝ) 1)
    (hh : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, ProportionalCut μ s P L r X (Y \ X))
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hdj : Disjoint S T) :
    ProportionalCut μ s P L r S T := by
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := choose_error (1+33*L) he
  obtain ⟨X,hX,h₁⟩ := approximate_mask hd hs hδ
  obtain ⟨Y,hY,h₂⟩ := approximate_mask hd ht hδ
  have hm := hd.measurable X hX
  have hn := (hd.measurable Y hY).diff hm
  obtain ⟨g,hg,hg',hp,hh'⟩ := (hh X hX Y hY).transfer h hr hm hn hs ht hδ
  refine ⟨g,hg,hg',hp,hh'.trans ?_⟩
  have hu : μ.real (X ∆ S)+μ.real ((Y \ X) ∆ T) ≤ 3*δ := by
    rw [symmDiff_comm X S]
    linarith only [h₁,h₂,disjoint_mass_gap μ hdj X Y]
  linarith only [hb,mul_le_mul_of_nonneg_left hu h.nonneg]

end Directions.Mantle
