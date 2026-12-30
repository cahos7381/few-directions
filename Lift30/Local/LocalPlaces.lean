/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalClockLift
public import Lift30.Local.LocalChartLift
public import Lift30.Local.LocalClockStep
public import Lift30.Local.LocalSecondAvoid
public import Lift30.Local.LocalSecondLaw
public import Lift30.Local.LocalSecondChart
public import Lift30.Local.LocalFlagCharts
public import Lift30.Local.LocalEscapeResult

/-!
# The local-place alternative for a stationary projective row
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average Spatial

attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [NormedField E] [MeasurableSpace E]
    [ProperSpace E] [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Flow Ω} {P : Ω → Profile} {Q D : Ω → ℤ → K × K} {g : Ω → Projective.Matrix K}
    {V Y S : Ω → ℤ → E} {φ : K →+* E}

theorem LocalChartData.escape (hd : LocalChartData F μ P Q D φ V Y S)
    (hp : LocalRowLaw F μ P) (hq : LocalCoordinates F μ Q D g)
    (hv : StableHorizontal F μ V) (hx : ∀ᵐ ω ∂μ, ¬ConvergesAt (Q ω) φ) :
    ClockMeanEscape μ S := by
  by_contra he
  obtain ⟨a,b,ha,hb,hne,hr,ht⟩ := hd.clock_step hp
  obtain ⟨G,ν,c,hg,hc,hs,hw⟩ :=
    stationary_center hp.stationary hd.measurableS ha hb hne hr ht he
  have hd' := hg.chart hd
  have hp' := hg.row hp
  have hv' := hg.stable hv
  have hn := hd'.avoid_second hp' (hg.coordinates hq) hc hw
  have hu := hd'.second hp' hv' hc hs hw hn
  have hz := hd'.second_converges hp' hv' hu
  obtain ⟨p,h₁,h₂⟩ := (hz.and (hg.projection.ae hx)).exists
  exact h₂ h₁

theorem LocalChartData.local_result (hd : LocalChartData F μ P Q D φ V Y S)
    (hp : LocalRowLaw F μ P) (hq : LocalCoordinates F μ Q D g) (hpair : LocalPairing E)
    (hx : ∀ᵐ ω ∂μ, ¬ConvergesAt (Q ω) φ) :
    ∀ᵐ ω ∂μ, LocalResult (P ω) (Q ω) (D ω) φ := by
  obtain ⟨ν,a,b,hg,hπ,hv,ha,_,he⟩ := hd.horizontal.stabilize hp
  have hd' := (hg.chart hd).rescale hv ha he
  have hp' := hg.row hp
  have hesc := hd'.escape hp' (hg.coordinates hq) hv (hg.projection.ae hx)
  have hr : RecenteredClock (ν : Measure (Ω × (ℤ → E))) (S ∘ Prod.fst) :=
    fun j => ⟨_,hp'.stationary.time j,hd'.recenter j⟩
  apply descend_fst hπ
  exact hpair.escape_result (q := Q ∘ Prod.fst) hp' hv hd'.measurableY
    (hd'.vertical hp' hv) hd'.measurableS hd'.zero hr hesc hd'.link hd'.projective

variable [Countable K]

theorem LocalCharts.on_divergence (ch : LocalCharts) (hpair : LocalPairing E)
    (hp : LocalRowLaw F μ P) (hq : LocalCoordinates F μ Q D g)
    (hx : ∀ᵐ ω ∂μ, ¬ConvergesAt (Q ω) φ) :
    ∀ᵐ ω ∂μ, LocalResult (P ω) (Q ω) (D ω) φ := by
  obtain ⟨G,ν,hg,hπ,V,Y,S,hd⟩ := flag_cover ch hp hq φ
  apply descend_fst hπ
  exact hd.local_result (hg.row hp) (hg.coordinates hq) hpair (hg.projection.ae hx)

theorem LocalCharts.local_result (ch : LocalCharts) (hpair : LocalPairing E)
    (hp : LocalRowLaw F μ P) (hq : LocalCoordinates F μ Q D g) (φ : K →+* E) :
    ∀ᵐ ω ∂μ, LocalResult (P ω) (Q ω) (D ω) φ := by
  obtain ⟨hm,hi⟩ := LocalCoordinates.converges_event hp.stationary hq φ
  let A := {ω | ¬ConvergesAt (Q ω) φ}
  have hA : MeasurableSet A := hm.compl
  have he (t k) : ∀ᵐ ω ∂μ, F.root ω t k ∈ A ↔ ω ∈ A :=
    (hi t k).mono fun _ h => not_congr h
  by_cases ha : μ A = 0
  · have hx : ∀ᵐ ω ∂μ, ConvergesAt (Q ω) φ := ae_iff.mpr ha
    exact hx.mono fun _ h => Or.inl h
  have : IsProbabilityMeasure (onEvent μ A) := onEvent_probability ha
  have h := ch.on_divergence hpair (hp.restrict hA he) (hq.ac (onEvent_ac μ A))
    (φ := φ) (onEvent_mem μ hA)
  have hh : μ.restrict A ≪ onEvent μ A :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  filter_upwards [(ae_restrict_iff' hA).mp (hh.ae_le h)] with ω hw
  by_cases hx : ConvergesAt (Q ω) φ
  · exact Or.inl hx
  exact hw hx

theorem localPlaces (ch : LocalCharts)
    (hp : ∀ (E : Type) [NormedField E] [MeasurableSpace E] [ProperSpace E] [BorelSpace E],
      LocalPairing E) : LocalPlaces := by
  intro Ω K E _ _ _ _ _ _ _ F μ _ P Q D g hrow hq φ
  exact ch.local_result (hp E) hrow hq φ

end Directions.BandGap.Lift

