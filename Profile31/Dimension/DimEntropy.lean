/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreExternal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Dimension
open Fibres Real
variable {A : Finset ℂ} {e : ℕ} {ι : Type*} {v : ι → ℂ}

/-- The rational span of a family of translations, viewed as a group of steps. -/
def flat (v : ι → ℂ) (s : Set ι) := (Submodule.span ℚ (v '' s)).toAddSubgroup

theorem mem_flat (v : ι → ℂ) (i : ι) : v i ∈ flat v {i} :=
  Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_singleton i))

theorem flat_mono (v : ι → ℂ) {s t : Set ι} (h : s ⊆ t) : flat v s ≤ flat v t :=
  (Submodule.toAddSubgroup_le _ _).mpr (Submodule.span_mono (Set.image_mono h))

private theorem flat_entropy (hv : LinearIndependent ℚ v) (A : Finset ℂ) (s : Finset ι) :
    ∑ i ∈ s, entropy A (flat v {i}) ≤ entropy A (flat v s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact entropy_nonnegative _ _
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm]
    refine (add_le_add_left ih _).trans (chain ?_ ?_ ?_ A)
    · intro t ht hu
      have hd := hv.disjoint_span_image (s := ↑s) (t := {i})
        (Set.disjoint_singleton_right.mpr (show i ∉ (↑s : Set ι) from hi))
      apply (Submodule.mem_bot ℚ).mp
      rw [← disjoint_iff.mp hd]
      exact ⟨ht, hu⟩
    · apply flat_mono
      simp
    · apply flat_mono
      simp

/-- Entropies along independent directions cost at most the entropy of the finite set. -/
theorem flag (hv : LinearIndependent ℚ v) (A : Finset ℂ) (s : Finset ι) :
    ∑ i ∈ s, entropy A (flat v {i}) ≤ (A.card:ℝ) * log A.card :=
  (flat_entropy hv A s).trans (entropy_ceiling _ _)

end Dimension

end ComplexGap


end Directions.Critical
