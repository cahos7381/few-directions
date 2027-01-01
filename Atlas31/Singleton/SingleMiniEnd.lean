/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniBridge
public import Atlas31.Singleton.MiniCertEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

/-- Every centrally symmetric critical fan with one point per ray and at
least three occupied central lines belongs to a classical family or to
one of the seven listed singleton models. -/
theorem single_listed {P : Finset ℂ} (C : ScaledFan P) (h : Critical P) (hs : 3≤C.s)
    (ht : C.T=1) (hd : ∀ i : ℤ, C.indexed.d i=1) (hf : ¬FourFamilies P) :
    Atlas.Listed Atlas.singles P :=
  C.single_listed_of_starts IndexedSpokes.miniStarts h hs ht hd hf

end ScaledFan

end Directions.Critical
