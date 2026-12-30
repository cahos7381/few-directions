module

public import Addenda.Incidence.QuartRare

/-!
# At 2n−4 directions one of the finite fibres accounts for almost every class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trace.Quartic Filter
open scoped Topology Classical

variable {n m : ℕ}

/-- The union is taken only over finite fibres, one for each value of the
    number of conics through exactly six points. -/
theorem direction_six_quartic (hn : 55002 ≤ n) (hv : Even n) :
    (pool n).Finite ∧ standard n ⊆ pool n ∧
    (n-2).choose 4 ≤ 4*(standard n).ncard + (n-2).choose 3 * cost (n-2) ∧
    4*(pool n).ncard ≤ (n-2).choose 4 + 252*((n+18)^3*2^19) :=
  Quartic.bounds hn hv

theorem direction_six_rare_even (hn : 55002 ≤ n) (hv : Even n) :
    4*(others n).ncard ≤ (n-2).choose 3 * cost (n-2) + 252*((n+18)^3*2^19) ∧
    ∀ f, f ≠ Spectrum.floorCount (n-2) → f ≠ Triple.value (n-2) →
      f ≠ Generic.target (n-2) → Spectrum.classes n 4 f ⊆ others n :=
  ⟨rare hn hv,fun _ hw ht hm => among hw ht hm hn⟩

theorem direction_six_majority (hn : 2*10^18 ≤ n) (hv : Even n) :
    (others n).ncard < (standard n).ncard :=
  majority hn hv

/-- Along the even integers the two quartic constants agree, and the share
    of the classes with exactly two extra quadrangles tends to one. -/
theorem direction_six_concentration :
    Tendsto (fun k : ℕ => ((standard (2*k)).ncard:ℝ) / (↑(2*k : ℕ):ℝ)^4) atTop (𝓝 ((1:ℝ)/96)) ∧
    Tendsto (fun k : ℕ => ((pool (2*k)).ncard:ℝ) / (↑(2*k : ℕ):ℝ)^4) atTop (𝓝 ((1:ℝ)/96)) ∧
    Tendsto (fun k : ℕ => ((standard (2*k)).ncard:ℝ) / (pool (2*k)).ncard) atTop (𝓝 1) :=
  main_limit

end Directions
