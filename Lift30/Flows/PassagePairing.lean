/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageGrid

/-!
# Local pairing over an arbitrary proper normed field
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} 
  {F : Flow Ω} {P : Ω → Profile} {R : Ω → CrossingRow}
  {p : Profile} {r : CrossingRow}

variable {E : Type*} [NormedField E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {V : Ω → ℤ → E} {η : Ω → ProbabilityMeasure (ℝ × E)}
  {Q : ∀ x, (R x).Schedule} {c : ℕ → ℝ × E} {n : ℕ} {k : ℕ × ℕ}


omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem zero_column : StationarySize μ (fun _ => stepSize (fun _ => (0:E))) :=
  ⟨fun _ => measurable_const,fun _ => ⟨id,MeasurePreserving.id _,ae_of_all _ fun _ => rfl⟩⟩

theorem pairing (E : Type*) [NormedField E] [MeasurableSpace E] [ProperSpace E] [BorelSpace E] :
    LocalPairing E := by
  intro Ω _ F μ _ P V Y N hr hv _ hy hN _
  obtain ⟨R,h,hq⟩ := build hr
  let Q := fun x => (hq x).some
  let c := TopologicalSpace.denseSeq (ℝ × E)
  obtain ⟨η,m⟩ := population hr hv
  have hp := comparison_sample_on (q := Q) (V := V) (μ := lawMeasure η) (c := c)
    (H := column F Q V c) (S := fun _ _ => (0:E))
    (h.stationary hr) hy zero_column (fun _ l => h.center_row m l)
    (fun _ _ => h.center_clock m) (fun _ _ => h.center_grid m)
    (ae_of_all _ (fun x _ _ => ⟨1,zero_le_one,column_bound x⟩)) hN.tendsto_atTop
  filter_upwards [hp,h.aligns,m.bounded,m.diffuse,m.support,m.law_limit]
    with x hx ha hb hd hs hl
  obtain ⟨s,hS,hs'⟩ := hx
  refine ⟨s,hS,η x,R x,Q x,c,TopologicalSpace.denseRange_denseSeq _,ha.v,?_,hs',
    hb,hd.1,hd.2,hs,hl⟩
  intro i j _
  rw [ha.label]
  rfl

end Directions.BandGap.Lift.Passage
