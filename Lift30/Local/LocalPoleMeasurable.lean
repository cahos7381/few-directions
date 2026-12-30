/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPoleRow
/-!
# Measurability of the row readout in the moving chart
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Pole

open Rank Projective
attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [Countable K] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {φ : K →+* E} {ξ : Ω → OnePoint E}

theorem measurable_read {I H : Type} [Countable I] [MeasurableSpace H] {f : Ω → I}
    (h : ∀ i, MeasurableSet {ω | f ω = i}) (g : I → H) :
    Measurable (fun ω => g (f ω)) := by
  intro A _
  have he : (fun ω => g (f ω)) ⁻¹' A = ⋃ i : {i // g i ∈ A}, {ω | f ω = i.val} := by
    ext ω
    constructor
    · exact fun hw => Set.mem_iUnion.mpr ⟨⟨f ω,hw⟩,rfl⟩
    intro hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    change f ω = i.val at hi
    change g (f ω) ∈ A
    rw [hi]
    exact i.property
  rw [he]
  exact MeasurableSet.iUnion fun i => h i.val

variable {x : Ω → K × K}

theorem measurable_flat (φ : K →+* E) (hξ : Measurable ξ)
    (hx : ∀ y, MeasurableSet {ω | x ω = y}) :
    Measurable (fun ω => flat (ξ ω) (image φ (x ω))) := by
  have hv : Measurable (fun ω => vector (ξ ω)) :=
    Measurable.ite (measurableSet_eq_fun hξ measurable_const) measurable_const
      (measurable_const.prodMk (measurable_unpoint.comp hξ))
  have hw := measurable_read hx (image φ)
  exact (hw.fst.mul hv.snd).sub (hw.snd.mul hv.fst)

omit [BorelSpace E] in
theorem measurable_vertical (φ : K →+* E) (hξ : Measurable ξ)
    (hx : ∀ y, MeasurableSet {ω | x ω = y}) :
    Measurable (fun ω => vertical (ξ ω) (image φ (x ω))) := by
  have hw := measurable_read hx (image φ)
  exact Measurable.ite (measurableSet_eq_fun hξ measurable_const) hw.snd hw.fst

theorem measurable_grad (φ : K →+* E) (hξ : Measurable ξ)
    (hx : ∀ y, MeasurableSet {ω | x ω = y}) :
    Measurable (fun ω => grad (ξ ω) (image φ (x ω))) :=
  (measurable_vertical φ hξ hx).div (measurable_flat φ hξ hx)

end Directions.BandGap.Lift.Pole
