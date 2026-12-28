module

public import Directions.Rigidity.BandGapAbsoluteRational

/-!
# A directed countable cover by uniform angular scales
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

variable {S T : Set ℝ}


def uniformDirections (μ : Measure ℂ) (γ : Measure ℝ) (K : Set ℂ)
    (a ε : ℝ) (S : Set ℝ) (q : PosRat) :=
  S ∩ {e | SmallGapAt μ γ K a ε (ratVal q) e}

theorem uniform_directions_directed (μ : Measure ℂ) [IsFiniteMeasure μ]
    (γ : Measure ℝ) (K : Set ℂ) (a ε : ℝ) (S : Set ℝ) :
    _root_.Directed (· ⊆ ·) (uniformDirections μ γ K a ε S) := by
  intro q r
  rcases le_total (ratVal q) (ratVal r) with h|h
  · exact ⟨q,Set.Subset.rfl,fun _ hu => ⟨hu.1,small_gap_mono hu.2 h⟩⟩
  exact ⟨r,fun _ hu => ⟨hu.1,small_gap_mono hu.2 h⟩,Set.Subset.rfl⟩

theorem uniform_directions_cover (μ : Measure ℂ) [IsFiniteMeasure μ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (hK : IsCompact K)
    (a : ℝ) (he : 0 < ε) (hs : e ∈ S) (hf : FlatAngle γ e) :
    e ∈ ⋃ q, uniformDirections μ γ K a ε S q := by
  have h₁ := flat_gap_ae_radius hf
  have h₂ := (partner_extra_vanishes μ hK a e).eventually_lt_const he
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₁.and h₂)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show 0 < δ from hδ)
  refine Set.mem_iUnion.mpr ⟨⟨q,hq⟩,hs,?_,?_⟩
  · intro d hd ht
    exact (hu (show d ∈ Set.Ioo 0 δ from ⟨hd,ht.trans hq'⟩)).1
  exact (hu (show (q:ℝ) ∈ Set.Ioo 0 δ from ⟨hq,hq'⟩)).2.le

end BandGap

end Directions
