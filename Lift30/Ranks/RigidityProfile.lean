module

public import Lift30.Ranks.RigidityCriterion

/-! # Pulling the stationary rigidity criterion back along a marked encoding -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Average
open Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K Ω : Type*} {F : Flow Ω} {mark : Ω → K}

theorem plots_encode {x : Ω} {J : ℕ} (hp : F.FinitePlots x J) :
    (flow K).FinitePlots (encode F mark x) J := by
  intro N
  obtain ⟨Q,D,h⟩ := hp N
  refine ⟨Q,D,h.injective,h.general,?_⟩
  intro t i k ht hi hk hs
  apply h.reads ht hi hk
  have hr : (flow K).rank (encode F mark x) = F.rank x := funext fun j =>
    funext (rank_encode F mark x j)
  rwa [Flow.Swap,← hr]

variable [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace Ω] {μ : Measure Ω}

theorem stationary_encode (hF : F.Stationary μ) (hm : Measurable mark) :
    (flow K).Stationary (μ.map (encode F mark)) := by
  apply Paths.stationary
  rintro ⟨t,i⟩
  have hs : Measurable (shift (t,i) : World K → World K) := (continuous_shift _).measurable
  have he := measurable_encode hF hm
  have hp := hF.root t i
  refine ⟨hs,?_⟩
  rw [Measure.map_map hs he,show shift (t,i) ∘ encode F mark =
    encode F mark ∘ (fun x => F.root x t i) from
      funext fun x => (encode_root F mark x t i).symm,
    ← Measure.map_map he hp.measurable,hp.map_eq]

variable [Nonempty K] [IsFiniteMeasure μ] {R : Readout K}
  {restore : World K → Ω} {P : Ω → Profile} {v : Ω → ℤ → Row.Speed}

/-- A single law of square averages handles all subsequent derivative witnesses.
Its profiles are recovered by the same measurable left inverse even when the
predicate transferred to a conditional law has no given measurability proof. -/
theorem AffineCriterion.obstruction (h : AffineCriterion R) (hF : F.Stationary μ)
    (hm : Measurable mark) (hr : Measurable restore)
    (hi : Function.LeftInverse restore (encode F mark))
    (he : ∀ᵐ x ∂μ, Encoded R (encode F mark x) (P x))
    (hplots : ∃ J, ∀ᵐ x ∂μ, F.FinitePlots x J)
    (hpre : ∀ᵐ x ∂μ, Tail.Preliminary (P x).grid (P x).V (P x).U (P x).T)
    (hT : ∀ j, Measurable (fun x => (P x).T j))
    (hclock : ∀ j, ∀ᵐ x ∂μ, ∀ i, (P (F.root x j 0)).T i = (P x).T (j+i) - (P x).T j)
    (ha : ∀ x i, (v x i : ℝ) = R.velocity (encode F mark x) i)
    (hl : ∀ᵐ x ∂μ, ∃ ξ : ProbabilityMeasure Row.Speed,
      NullSingletonClass (ξ : Measure Row.Speed) ∧ Row.RowLaw (v x) (ξ : Measure Row.Speed)) :
    ∀ᵐ x ∂μ, Tail.Supply (P x).grid (P x).V (P x).U (P x).T ∧
      ClockRigidity (P x).V (Tail.time (P x).grid (P x).T) (Tail.meets (P x).grid) := by
  obtain ⟨J,hplots⟩ := hplots
  let _ := TopologicalSpace.metrizableSpaceMetric (World K)
  obtain ⟨ν,hν,hbind,hlim⟩ := empirical_encoding hF hm
  let Q := P ∘ restore
  have hf := measurable_encode hF hm
  have hg : ∀ᵐ x ∂μ, Generous R (encode F mark x) :=
    ae_of_ae_map hf.aemeasurable <| generous (stationary_encode hF hm) R
  have hgood : ∀ᵐ x ∂μ, ∀ᵐ w ∂(ν x : Measure (World K)),
      Encoded R w (Q w) ∧ (∃ J, (flow K).FinitePlots w J) ∧
        Tail.Preliminary (Q w).grid (Q w).V (Q w).U (Q w).T := by
    apply ae_recover hf hr hi hν hbind
    filter_upwards [he,hplots,hpre] with x hx hp hu
    simp only [Q,Function.comp_apply,hi x]
    exact ⟨hx,⟨J,plots_encode hp⟩,hu⟩
  have hclk : ∀ᵐ x ∂μ, ∀ j, ∀ᵐ w ∂(ν x : Measure (World K)), ∀ i,
      (Q (shift (j,0) w)).T i = (Q w).T (j+i) - (Q w).T j := by
    apply ae_all_iff.mpr
    intro j
    apply ae_recover hf hr hi hν hbind
    filter_upwards [hclock j] with x hx
    simp only [Q,Function.comp_apply,← encode_root,hi x,hi (F.root x j 0)]
    exact hx
  filter_upwards [he,hlim,hgood,hclk,hg,hl] with x hx hi' hu ht hg' hξ
  obtain ⟨ξ,hd,hl'⟩ := hξ
  refine hx.obstruction_data hg' (ha x) hd hl' (ν := ν x) ⟨typical_encoding hi'.1,?_,?_⟩
  · exact hu.mono fun _ hw => hw.1.base
  · exact h (ν x) Q hi'.2 (fun j => (hT j).comp hr) ht hu

end Lift30.Second
