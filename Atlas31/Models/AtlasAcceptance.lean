/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasCheck
public import Atlas31.Models.AtlasSpecs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Validation of the symmetric catalogue by integer reduction in the kernel. -/

namespace Atlas

def accepts (q : Spec) := check q.1 q.2

private theorem cut {L : List Spec} (n : ℕ)
    (h : (L.take n).all accepts = true) (k : (L.drop n).all accepts = true) :
    L.all accepts = true := by
  rw [← List.take_append_drop n L,List.all_append,h,k]
  rfl

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem rational_checked : rational.all accepts = true := by
  refine cut 32 ?_ ?_
  · decide +kernel
  refine cut 16 ?_ ?_
  · decide +kernel
  refine cut 8 ?_ ?_
  · decide +kernel
  refine cut 4 ?_ ?_
  · decide +kernel
  refine cut 2 ?_ ?_
  · decide +kernel
  refine cut 1 ?_ ?_
  · decide +kernel
  refine cut 1 ?_ ?_ <;> decide +kernel

theorem extras_checked : extras.all accepts = true := by decide +kernel

theorem singles_checked : singles.all accepts = true := by decide +kernel

theorem repeated_checked : repeated.all accepts = true := by decide +kernel

theorem all_checked : specs.all accepts = true := by
  simp only [specs,List.all_append,rational_checked,extras_checked,singles_checked,repeated_checked]
  rfl

theorem specs_valid : ∀ q ∈ specs, Critical (model q) ∧ ¬ FourFamilies (model q) ∧
    (model q).card = 2*q.2.flatten.length + 1 := by
  intro q hq
  exact valid (d := q.1) (W := q.2) (List.all_eq_true.mp all_checked q hq)

theorem catalogue_valid {P : Finset ℂ} (hp : P ∈ catalogue) :
    Critical P ∧ ¬ FourFamilies P := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hc,hn,_⟩ := specs_valid q hq
  exact ⟨hc,hn⟩

end Atlas


end Directions.Critical
