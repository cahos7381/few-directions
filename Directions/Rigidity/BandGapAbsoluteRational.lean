module

public import Directions.Rigidity.BandGapAbsoluteFlat

/-!
# The uniform gap condition is measurable by testing only rational radii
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


theorem gap_real_from_rat [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ q : PosRat, ratVal q < t → FlatGap γ e (ratVal q))
    (hd : 0 < d) (ht : d < t) : FlatGap γ e d := by
  intro i
  have h₁ := (window_right γ e (2*d)).comp (right_dilation (by norm_num : (0:ℝ) < 2) d)
  have h₂ := ((side_right γ e i d).sub
    ((side_right γ e i (d/2)).comp (right_half d))).const_mul 16
  by_contra! hn
  have hh := (h₁.sub h₂).eventually_const_lt (sub_pos.mpr hn)
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show d < δ from hδ) ht)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hq'
  exact (h ⟨q,hd.trans hq⟩ hb i).not_gt
    (sub_pos.mp (he (show (q:ℝ) ∈ Set.Ioo d δ from ⟨hq,ha⟩)))

theorem flat_gap_measurable (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ]
    (d : ℝ) : MeasurableSet {e | FlatGap γ e d} := by
  unfold FlatGap
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (window_measurable γ _)
    (measurable_const.mul ((side_measurable γ i d).sub (side_measurable γ i _)))

theorem small_gap_measurable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hK : IsCompact K) (a ε t : ℝ) :
    MeasurableSet {e | SmallGapAt μ γ K a ε t e} := by
  have he : {e | SmallGapAt μ γ K a ε t e} =
      {e | ∀ q : PosRat, ratVal q < t → FlatGap γ e (ratVal q)} ∩
        {e | μ.real (partnerExtra K a e t) ≤ ε} := by
    ext e
    exact ⟨fun he => ⟨fun q hq => he.1 _ q.property hq,he.2⟩,
      fun he => ⟨fun _ => gap_real_from_rat he.1,he.2⟩⟩
  rw [he]
  simp only [Set.ofPred_forall]
  exact (MeasurableSet.iInter fun q : PosRat => MeasurableSet.iInter fun _ =>
      flat_gap_measurable γ (ratVal q)).inter
    (measurableSet_le (partner_extra_mass μ hK a t) measurable_const)

end BandGap

end Directions
