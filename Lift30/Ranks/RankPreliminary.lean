/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankGrid
public import Lift30.Ranks.RankLayerLimit

public import Lift30.Fields.RealRow

/-!
# A normalized physical row gives the preliminary row and its finite readback
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

open Directions.LatticeGap

variable {d : Diagram} {x u τ v : ℤ → ℝ} {a b : ℝ}

def Law (V : ℤ → ℝ) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, NullSingletonClass (ν : Measure ℝ) ∧
    Tendsto (rankLaw V) atTop (𝓝 ν)

theorem Calibrated.preliminary (h : Calibrated x u τ v a b) (hp : Physical d x u τ v)
    (hm : d.Matching) (hr : d.Motion) (hl : Law (fun i => -v i)) :
    Tail.Preliminary (d.grid hm) (fun i => -v i) (fun i => u i/a) (fun j => τ j/b) where
  speed i := by rw [abs_neg]; exact hp.drifts.speed hr i
  inj := fun _ _ he => hp.distinct (neg_injective he)
  law := hl
  first := h.growth.normalize h.positive
  second := h.rate.normalize h.clock
  hit i k hik := by
    change u k/a-u i/a = τ (d.hit i k)/b*(-v k- -v i)
    rw [d.hit_symm hik, h.crossing hp.crossing k i, mul_comm]
  move := hr
  symm i j := by
    by_cases hij : i = j
    · rw [hij]
    exact d.hit_symm hij

theorem Frame.slope_inj {F : Frame} (hf : F.Valid) : Injective F.slope := by
  intro s t h
  unfold Frame.slope at h
  exact mul_left_cancel₀ hf.2 (add_right_cancel ((div_left_inj₀ hf.1).mp h))

variable {F : ℕ → Frame} {t X U : Clock} {θ : Ratios}

theorem ChartLimit.readback (h : ChartLimit F t X U τ v u) (hm : d.Matching)
    (hi : Injective v) (hc : Intercepts d v u τ) (he : Realizes d t X U)
    (hr : Layered θ t) : Tail.Readback (d.grid hm) v u τ := by
  refine ⟨fun i n => (F n).first (X n i),fun i n => (F n).second (X n i) (U n i),
    fun j n => (F n).slope (t n j.val),
    ⟨hi,?_,h.horizontal,h.vertical,fun j => h.time j.val,?_⟩,?_⟩
  · intro i j k hk
    have hh : d.hit i j = k.val := hk.2
    rw [hc i j,hh,mul_comm]
    rfl
  · intro i j k hk
    have hh : d.hit i j = k.val := hk.2
    filter_upwards [h.crossing he i j] with n hn
    rw [hn,hh,mul_comm]
  obtain ⟨B,hB⟩ := hr.apart
  refine ⟨B,?_⟩
  intro i j hij
  filter_upwards [h.valid,hB i.val j.val hij] with n hn hn'
  exact (Frame.slope_inj hn).ne hn'

theorem Calibrated.row (h : Calibrated x u τ v a b) (hp : Physical d x u τ v)
    (hm : d.Matching) (hr : d.Motion) (hl : Law (fun i => -v i))
    (hf : ChartLimit F t X U τ x u) (he : Realizes d t X U) (hs : Layered θ t) :
    Tail.Preliminary (d.grid hm) (fun i => -v i) (fun i => u i/a) (fun j => τ j/b) ∧
      Tail.Readback (d.grid hm) (fun i => -v i) (fun i => u i/a) (fun j => τ j/b) := by
  have hg := h.preliminary hp hm hr hl
  obtain ⟨G,hG⟩ := h.chart hf
  exact ⟨hg,hG.readback hm hg.inj (h.crossing hp.crossing) he hs⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y Z χ : Ω → ℤ → ℝ} {D : Ω → Diagram}

theorem SpaceLaw.calibrated (h : SpaceLaw μ Y χ) (hm : MarkLaw μ D Z) :
    ∀ᵐ ω ∂μ, ∀ v, Physical (D ω) (Z ω) (Y ω) (χ ω) v →
      ∃ a b, Calibrated (Z ω) (Y ω) (χ ω) v a b := by
  filter_upwards [h.slope hm,hm.windows] with ω hs hw v hp
  obtain ⟨a,ha,hu⟩ := hs v hp
  exact ⟨a,hp.calibrated (hw v hp.drifts) ha hu⟩

theorem SpaceLaw.row (h : SpaceLaw μ Y χ) (hm : MarkLaw μ D Z) :
    ∀ᵐ ω ∂μ, ∀ v, Physical (D ω) (Z ω) (Y ω) (χ ω) v →
      ∀ hM : (D ω).Matching, (D ω).Motion → Law (fun i => -v i) →
      ∀ (F : ℕ → Frame) (t X U : Clock) (θ : Ratios),
      ChartLimit F t X U (χ ω) (Z ω) (Y ω) → Realizes (D ω) t X U → Layered θ t →
      ∃ a b, 0 < a ∧ 0 < b ∧ Tail.Preliminary ((D ω).grid hM)
        (fun i => -v i) (fun i => Y ω i/a) (fun j => χ ω j/b) ∧
        Tail.Readback ((D ω).grid hM) (fun i => -v i) (fun i => Y ω i/a)
          (fun j => χ ω j/b) := by
  filter_upwards [h.calibrated hm] with ω hw v hp hM hr hl F t X U θ hf he hs
  obtain ⟨a,b,hh⟩ := hw v hp
  exact ⟨a,b,hh.positive,hh.clock,hh.row hp hM hr hl hf he hs⟩

end Directions.BandGap.Lift.Rank

