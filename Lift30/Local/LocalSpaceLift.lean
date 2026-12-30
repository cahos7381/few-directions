/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRowLaw

/-!
# Trivial spatial extensions and strictly invariant representatives
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average

variable {Ω Z : Type*}

def spaceLift (F : Flow Ω) (Z : Type*) : Axis (Ω × Z) where
  move i p := (F.space.move i p.1,p.2)
  zero p := by simp [F.space.zero]
  add i j p := by simp [F.space.add]

variable [MeasurableSpace Ω] {F : Flow Ω} {μ : Measure Ω}

theorem space_version {X : Type*} [MeasurableSpace X] [MeasurableEq X] {f : Ω → X}
    (hs : F.Stationary μ) (hf : Measurable f)
    (h : ∀ k, ∀ᵐ ω ∂μ, f (F.space.move k ω) = f ω) (x₀ : X) :
    ∃ g : Ω → X, Measurable g ∧ (∀ k ω, g (F.space.move k ω) = g ω) ∧ g =ᵐ[μ] f := by
  classical
  let A := {ω | ∀ k, f (F.space.move k ω) = f ω}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun
      (hf.comp (hs.space k).measurable) hf
  refine ⟨A.piecewise f (fun _ => x₀),hf.piecewise hA measurable_const,?_,?_⟩
  · intro k ω
    have ha : F.space.move k ω ∈ A ↔ ω ∈ A := by
      constructor
      · intro hw j
        have h₁ := hw (j-k)
        have h₂ := hw (-k)
        rw [← F.space.add,sub_add_cancel] at h₁
        rw [← F.space.add,neg_add_cancel,F.space.zero] at h₂
        exact h₁.trans h₂.symm
      intro hw j
      rw [← F.space.add,hw,hw]
    by_cases hw : ω ∈ A
    · simp [Set.piecewise,hw,ha,hw k]
    simp [Set.piecewise,hw,ha]
  filter_upwards [ae_all_iff.mpr h] with ω hw
  simp [Set.piecewise,show ω ∈ A from hw]

end Directions.BandGap.Lift

