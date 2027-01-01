/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedFinish
public import Critical31.Fan.CriticalFanFour

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P)

theorem repeated_tricolumnar (S : MixedSymbolic) (G : MixedGraph) (h : Critical P)
    (hs : 3 ≤ C.s) (hw : 25 ≤ C.indexed.weight)
    (hd : ∃ i : ℤ, 1 < C.indexed.d i) : Tricolumnar P := by
  obtain ⟨ht,⟨i,ha,hb,hc,hd,h₁,h₂⟩|⟨i,hi⟩⟩ := C.indexed.repeated_classify S G hs hw hd
  · exact C.four_points h ht hs i ha hb hc hd h₁ h₂
  exact C.tricolumnar_of_row hs ht hi

end ScaledFan

end Directions.Critical
