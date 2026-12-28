module

public import Directions.Rigidity.Trace27EveryWindow

/-!
# Closed coding of a single test and continuity at atomless limits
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
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}
variable {α β γ : Measure ℝ}

abbrev Code := ℝ × (ℚ → ℝ)

def encode (L : ℝ) (γ : Measure ℝ) : Code :=
  (L,fun q => lineCDF γ (q : ℝ))

def closedPass (H r : ℝ) (X Y : Set ℝ) : Set Code :=
  closure {u | ∃ L γ, IsFiniteMeasure γ ∧ InBox γ H ∧ OneTest L r X Y γ ∧ encode L γ = u}

theorem closedPass_closed (H r : ℝ) (X Y : Set ℝ) : IsClosed (closedPass H r X Y) :=
  isClosed_closure

theorem closedPass_intro [IsFiniteMeasure γ] (hb : InBox γ H) (ht : OneTest L r X Y γ) :
    encode L γ ∈ closedPass H r X Y :=
  subset_closure ⟨L,γ,inferInstance,hb,ht,rfl⟩

theorem encode_meas {Ω : Type*} [MeasurableSpace Ω] {l : Ω → ℝ} {Z : Ω → Measure ℝ}
    (hl : Measurable l) (hz : Measurable Z) :
    Measurable (fun a => encode (l a) (Z a)) :=
  hl.prodMk (Measurable.of_eval fun _ =>
    ((Measure.measurable_coe measurableSet_Iic).comp hz).ennreal_toReal)

theorem squeeze_rational [IsFiniteMeasure γ] [NullSingletonClass γ]
    {Z : ℕ → Measure ℝ} [∀ n,IsFiniteMeasure (Z n)]
    (hq : ∀ q : ℚ, Tendsto (fun n => lineCDF (Z n) (q:ℝ)) atTop (𝓝 (lineCDF γ q))) :
    WeakCDF Z γ := by
  intro y
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨v,hv,ht⟩ := rational_above (show -y < -y+1 by linarith)
    have hl : Tendsto (fun j => ((-v j : ℚ) : ℝ)) atTop (𝓝 y) := by simpa using ht.neg
    obtain ⟨j,hj⟩ := (((lineCDF_cont γ).tendsto y).comp hl).eventually_const_lt ha |>.exists
    have he : ((-v j : ℚ) : ℝ) ≤ y := by push_cast; linarith [(hv j).1]
    filter_upwards [(hq (-v j)).eventually_const_lt hj] with n hn
    exact hn.trans_le (lineCDF_mono (Z n) he)
  · intro a ha
    obtain ⟨v,hv,ht⟩ := rational_above (show y < y+1 by linarith)
    obtain ⟨j,hj⟩ := (((lineCDF_cont γ).tendsto y).comp ht).eventually_lt_const ha |>.exists
    filter_upwards [(hq (v j)).eventually_lt_const hj] with n hn
    exact lt_of_le_of_lt (lineCDF_mono (Z n) (hv j).1.le) hn

theorem closedPass_elim [IsFiniteMeasure γ] [NullSingletonClass γ]
    {a b c d : ℝ} (hb : InBox γ H)
    (ht : encode L γ ∈ closedPass H r (Ioc a b) (Ioc c d)) :
    OneTest L r (Ioc a b) (Ioc c d) γ := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp ht
  choose l Z hi hz hv he using hu
  have : ∀ j,IsFiniteMeasure (Z j) := hi
  rw [← funext he] at hl
  have hq : ∀ q : ℚ, Tendsto (fun n => lineCDF (Z n) (q:ℝ)) atTop (𝓝 (lineCDF γ q)) :=
    tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp hl)
  have hw := squeeze_rational hq
  exact pass_fraction_limit hw (hw.restrict_Ioc a b) (hw.restrict_Ioc c d)
    hb (hb.restrict _) (hb.restrict _) hz (fun j => (hz j).restrict _) (fun j => (hz j).restrict _)
    (continuous_fst.continuousAt.tendsto.comp hl) tendsto_const_nhds hv

end LayerBridge

end Trace
end Directions
