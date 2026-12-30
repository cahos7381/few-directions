module

public import Addenda.Incidence.TrineBounds

/-!
# Sharp cubic order away from the dominant finite fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trace.Trine Trace.Quartic
open scoped Classical
variable {Y X : Finset ℂ} {h n : ℕ}

theorem direction_six_triples (g : TripleSet h Y) :
    key Y ∉ roots h ∧ Tangencies.blocked h (key Y) = ∅ ∧
    (∀ X, TripleSet h X → key X=key Y → X=Y) ∧
    (40 < h → Trine.square h Y → 6 ≤ extra (roots h) (key Y) ∧
      seat h (key Y) ∈ Spectrum.classes (h+2) 4 (Spectrum.floorCount h + extra (roots h) (key Y))) :=
  ⟨g.outside,g.clear,fun _ a => g.unique a,fun hh he =>
    ⟨g.extras hh he,(g.model_one hh).2.2.2.2.1⟩⟩

theorem direction_six_cubic (hn : 55002 ≤ n) (hv : Even n) :
    (n-2).choose 3 ≤ 4*(others n).ncard + 2*((n-2).choose 2*fee (n-2)) ∧
    n^3 ≤ 24*(others n).ncard + 21*10^15*n^2 ∧ 24*(others n).ncard ≤ 12*10^16*n^3 :=
  ⟨Trine.compare hn hv,Trine.precise hn hv⟩

theorem direction_six_cubic_sharp (hn : 10^18 ≤ n) (hv : Even n) :
    n^3 ≤ 25*(others n).ncard ∧ (others n).ncard ≤ 5*10^15*n^3 :=
  Trine.sharp hn hv

end Directions
