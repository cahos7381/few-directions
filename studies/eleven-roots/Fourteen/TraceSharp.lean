/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.TraceCount

/-!
# The complete torsion row and the sharp obstruction at ten
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion
open scoped ComplexConjugate

namespace TracePole

variable {q : ℕ} {z : ℂ}

theorem full_ten (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) (hne : q≠10) :
    torsion (graph z) = (vertices q z : Set ℂ) := by
  have h := torsion_finite (proper hq hz) (mixed hq hz)
  have hs := vertices_dom hq hz
  have hl : (torsion (graph z)).ncard ≤ 10 := by
    by_contra! hc
    exact hne (exceptional hq hz hc)
  rw [Set.ncard_eq_toFinset_card _ h] at hl
  have hi : vertices q z ⊆ h.toFinset := by
    intro x hx
    exact h.mem_toFinset.mpr (dom_subset _ (by omega : 0<6*q) (hs hx))
  have he := eq_of_subset_of_card_le hi (hl.trans_eq (vertices_card hq hz).symm)
  rw [he,Set.Finite.coe_toFinset]

/-- The ten marked inputs stay complete on the whole torsion circle
except at order sixty, when the four other points are also in that group. -/
theorem trace_counts (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) :
    (graph z).Proper ∧ (graph z).Mixed ∧
    (torsion (graph z)).ncard = (if q=10 then 14 else 10) ∧
    torsion (graph z) = (dom (graph z) (6*q) : Set ℂ) := by
  have hf := proper hq hz
  have hg := mixed hq hz
  refine ⟨hf,hg,?_⟩
  split_ifs with hv
  · subst q
    have he := sixty hz
    have hd := realization (by decide : 0 < 60) (filter_subset ..) he hf hg
      (fun _ hx => (mem_filter.mp hx).2)
    exact ⟨by rw [hd,Set.ncard_coe_finset];exact he, hd⟩
  have ht := full_ten hq hz hv
  refine ⟨by rw [ht,Set.ncard_coe_finset,vertices_card hq hz],?_⟩
  exact Set.Subset.antisymm (ht ▸ coe_subset.mpr (vertices_dom hq hz))
    (dom_subset _ (by omega))

theorem no_completion (hz : IsPrimitiveRoot z (6*q)) (hlarge : 10 < q) :
    ¬ ∃ A : Finset ℂ, Extremal A ∧ vertices q z ⊆ A := by
  rintro ⟨A,h,hs⟩
  have he := h.sixty (hs (endpoints q z).2) (hs (endpoints q z).1)
  rw [one_pow] at he
  exact hz.pow_ne_one_of_pos_of_lt (by decide) (by omega) he

end TracePole

end Fourteen
