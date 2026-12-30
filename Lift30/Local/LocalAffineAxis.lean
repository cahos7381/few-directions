/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalOrbitFiber
public import Lift30.Local.LocalSteps
/-!
# Invertible measure-preserving axes for the compactified affine line
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Average
attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω E : Type*} [NormedField E] [ProperSpace E] {T : Axis Ω} {a b : Ω → E}

def affineStep (T : Axis Ω) (a b : Ω → E) :=
  skewStep T.pos (fun ω => chartShift (a ω) (b ω))

def affineBack (T : Axis Ω) (a b : Ω → E) :=
  skewStep T.neg (fun ω => pointAffine (a (T.neg ω)) (b (T.neg ω)))

omit [ProperSpace E] in
theorem affineStep_left (T : Axis Ω) (hne : ∀ ω, a ω ≠ 0) (b : Ω → E) :
    Function.LeftInverse (affineBack T a b) (affineStep T a b) := by
  rintro ⟨ω,z⟩
  simp only [affineStep,affineBack,skewStep,T.inverse ω]
  exact Prod.ext rfl (chartShift_right (hne ω) _ z)

omit [ProperSpace E] in
theorem affineStep_right (T : Axis Ω) (hne : ∀ ω, a ω ≠ 0) (b : Ω → E) :
    Function.LeftInverse (affineStep T a b) (affineBack T a b) := by
  rintro ⟨ω,z⟩
  exact Prod.ext (T.inverse' ω) (chartShift_left (hne (T.neg ω)) _ z)

def affineAxis (T : Axis Ω) (hne : ∀ ω, a ω ≠ 0) (b : Ω → E) :=
  stepAxis (affineStep_left T hne b) (affineStep_right T hne b)

omit [ProperSpace E] in
theorem affineAxis_pos (T : Axis Ω) (hne : ∀ ω, a ω ≠ 0) (b : Ω → E) :
    (affineAxis T hne b).pos = affineStep T a b := stepAxis_pos _ _

omit [ProperSpace E] in
theorem affineAxis_fst (T : Axis Ω) (hne : ∀ ω, a ω ≠ 0) (b : Ω → E) (j : ℤ)
    (p : Ω × OnePoint E) : ((affineAxis T hne b).move j p).1 = T.move j p.1 := by
  apply axis_semiconj (p := Prod.fst) (U := affineAxis T hne b) (V := T) _ j p
  rw [affineAxis_pos]
  exact fun _ => rfl

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] {ν : Measure (Ω × OnePoint E)}

theorem affineAxis_preserving (ht : Measurable T.neg) (ha : Measurable a) (hb : Measurable b)
    (hne : ∀ ω, a ω ≠ 0) (h : MeasurePreserving (affineStep T a b) ν ν) :
    (affineAxis T hne b).Preserves ν := by
  apply axis_preserving_pos
  · rwa [affineAxis_pos]
  rw [affineAxis,stepAxis_neg]
  apply measurable_skewStep ht
  exact measurable_pointAffine (ha.comp (ht.comp measurable_fst))
    (hb.comp (ht.comp measurable_fst)) measurable_snd

end Directions.BandGap.Lift
