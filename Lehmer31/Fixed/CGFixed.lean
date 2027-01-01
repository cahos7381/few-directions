/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGDirections
public import Lehmer31.Complex.CGForward
public import Lehmer31.Fixed.CGInactive

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! A complete unconditional criterion for a fixed external template. -/

theorem template_iff {T : Finset Point} (he : ∀ z∈T,z.2≠0) :
    TemplateGap T ↔ Admissible T := by
  refine ⟨?_,fixed_template⟩
  rintro ⟨C,hC,h⟩
  by_contra ht
  obtain ⟨A,_,_,ha,hh⟩ := inactive T he ht C hC 2
  exact hh.not_ge (h A ha)

end ComplexGap

end Directions.Critical
