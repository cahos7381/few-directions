/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalSpecialPlaces

/-!
# Simultaneous local limits for all charts of the intrinsic clock field
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift

open Rank LatticeGap Projective

namespace LocalPlaces

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Flow Ω} {P : Ω → Profile}

def FieldLimits (K : IntermediateField ℚ ℝ) [NumberField K] (p : Profile) : Prop :=
  ∀ (Q : ℤ → K × K) (C : Chart) (b : ℂ) (x y : Tail.Active p.grid → K),
    Tail.Represents K.val Q p.V p.U C b → Tail.Axis p.grid Q x y →
      Tail.FiniteAlternatives Q ∧ Tail.ArchAlternatives p.grid p.V x y Q K.val

theorem field (h : LocalPlaces) (hr : LocalRowLaw F μ P)
    (K : IntermediateField ℚ ℝ) [NumberField K] :
    ∀ᵐ ω ∂μ, over K (P ω) → FieldLimits K (P ω) := by
  apply hr.branch
  intro ν hν hl hk
  filter_upwards [h.finite hl hk,h.archimedean hl hk] with ω hf ha Q C b x y hq hd
  exact ⟨hf Q C b hq,ha Q C b x y hq hd⟩

theorem limits (h : LocalPlaces) (hr : LocalRowLaw F μ P) :
    ∀ᵐ ω ∂μ, Tail.LocalLimits (P ω).grid (P ω).V (P ω).U (P ω).T := by
  have := Tail.count_fields
  have he : ∀ᵐ ω ∂μ, ∀ L : Tail.RealFields, let _ := L.property
      over L.val (P ω) → FieldLimits L.val (P ω) := by
    apply ae_all_iff.mpr
    intro L
    let := L.property
    exact h.field hr L.val
  filter_upwards [he,hr.input] with ω hw hi hK
  have hv : Valid (P ω) := ⟨hi⟩
  exact hw ⟨_,hK⟩ hv.knows.coeff

end LocalPlaces
end Directions.BandGap.Lift
