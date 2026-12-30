/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalFlagCode
public import Lift30.Flows.LawShift

/-!
# Two-sided axes from an invertible measurable step
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Average
variable {Ω X : Type*} {T S : Ω → Ω}

def stepAxis (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S) : Axis Ω where
  move i ω := orbitPoint T S ω i
  zero ω := by simp [orbitPoint]
  add i j ω := by
    induction i using Int.induction_on with
    | zero => simp [orbitPoint]
    | succ n ih =>
      rw [← orbitPoint_step hTS,← ih,orbitPoint_step hTS]
      congr 1
      omega
    | pred n ih =>
      apply hST.injective
      rw [orbitPoint_step hTS,orbitPoint_step hTS,sub_add_cancel,← ih]
      congr 1
      omega

theorem stepAxis_pos (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S) :
    (stepAxis hST hTS).pos = T := by
  funext ω
  simp [Axis.pos,stepAxis,orbitPoint]

theorem stepAxis_neg (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S) :
    (stepAxis hST hTS).neg = S := by
  funext ω
  simp [Axis.neg,stepAxis,orbitPoint]

theorem axis_semiconj {U : Axis Ω} {V : Axis X} {p : Ω → X}
    (h : Function.Semiconj p U.pos V.pos) (i : ℤ) :
    Function.Semiconj p (U.move i) (V.move i) := by
  intro ω
  induction i using Int.induction_on with
  | zero => rw [U.zero,V.zero]
  | succ n ih =>
    rw [add_comm,U.add,V.add]
    exact (h _).trans (congrArg V.pos ih)
  | pred n ih =>
    apply V.inverse.injective
    rw [← h]
    simp only [Axis.pos,← U.add,← V.add]
    rw [show 1+(-↑n-1:ℤ) = -(n:ℤ) by omega]
    exact ih

theorem axis_commutes_pos {U V : Axis Ω} (h : Function.Commute U.pos V.pos) :
    U.Commutes V := by
  intro i j
  have hh : Function.Commute (U.move i) V.pos :=
    fun x => (axis_semiconj (U := U) (V := U) h.symm i x).symm
  exact axis_semiconj (U := V) (V := V) hh j

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem preserve_inverse (hT : MeasurePreserving T μ μ) (hS : Measurable S)
    (hST : Function.LeftInverse S T) : MeasurePreserving S μ μ := by
  refine ⟨hS,?_⟩
  calc
    _ = (μ.map T).map S := congrArg (Measure.map S) hT.map_eq.symm
    _ = _ := by rw [Measure.map_map hS hT.measurable,
      show S ∘ T = id from funext hST,Measure.map_id]

theorem axis_preserving_pos {U : Axis Ω} (hU : MeasurePreserving U.pos μ μ)
    (hV : Measurable U.neg) : U.Preserves μ := by
  intro i
  rcases le_total 0 i with h|h
  · have he : U.move i = U.pos^[i.toNat] := by
      funext ω
      simpa only [Int.toNat_of_nonneg h] using U.nat_move i.toNat ω
    rw [he]
    exact hU.iterate _
  have he : U.move i = U.neg^[(-i).toNat] := by
    funext ω
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr h),neg_neg] using U.neg_move (-i).toNat ω
  rw [he]
  exact (preserve_inverse hU hV U.inverse).iterate _

theorem axis_ae_propagate {U : Axis Ω} (hU : U.Preserves μ) {P : Ω → ℤ → Prop}
    (h₀ : ∀ᵐ ω ∂μ, P ω 0)
    (he : ∀ j, ∀ᵐ ω ∂μ, P (U.pos ω) j ↔ P ω (j+1)) :
    ∀ᵐ ω ∂μ, ∀ j, P ω j := by
  apply ae_all_iff.mpr
  intro j
  induction j using Int.induction_on with
  | zero => exact h₀
  | succ n ih =>
    filter_upwards [(hU 1).quasiMeasurePreserving.ae ih,he n] with ω hω h
    exact h.mp hω
  | pred n ih =>
    have he' := (hU (-1)).quasiMeasurePreserving.ae (he (-(n:ℤ)-1))
    have hi := (hU (-1)).quasiMeasurePreserving.ae ih
    filter_upwards [he',hi] with ω hω h
    rw [show U.pos (U.move (-1) ω) = ω from U.inverse' _, sub_add_cancel] at hω
    exact hω.mpr h

end Directions.BandGap.Lift
