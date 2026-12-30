module

public import Addenda.Limits.BandGapPolygonFactor

/-!
# Counting arbitrary finite families of extensions by their exact orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


theorem polygon_partition {ι : Type*} (hp : 5 ≤ P.card) (ho : ExactOrder P h)
    (hk : 0 < k) (T : ι → Finset ℂ) (hT : ∀ i, P ⊆ T i) (q : ι → Prop)
    (V : Finset ι) (hV : ∀ i, i ∈ V ↔ q i ∧ FitsOrder (T i) (h*k)) :
    (∑ d ∈ k.divisors, {i : ι | q i ∧ ExactOrder (T i) (h*d)}.ncard) = V.card := by
  let F := fun d : ℕ => V.filter (fun i => ExactOrder (T i) (h*d))
  have hf (d : ℕ) (hd : d ∈ k.divisors) :
      {i : ι | q i ∧ ExactOrder (T i) (h*d)} = ↑(F d) := by
    ext i
    simp only [Set.mem_ofPred_eq,mem_coe,F,mem_filter,hV]
    exact ⟨fun h => ⟨⟨h.1,(polygon_factor hp ho hk (hT i)).mpr ⟨d,hd,h.2⟩⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have hd : (↑k.divisors : Set ℕ).PairwiseDisjoint F := by
    intro d _ e _ hne
    apply disjoint_left.mpr
    intro i hi hi'
    exact hne (polygon_factor_unique ho.1 (mem_filter.mp hi).2 (mem_filter.mp hi').2)
  have he : k.divisors.biUnion F = V := by
    ext i
    rw [mem_biUnion]
    constructor
    · rintro ⟨d,_,hi⟩
      exact (mem_filter.mp hi).1
    intro hi
    obtain ⟨d,hd',ho'⟩ := (polygon_factor hp ho hk (hT i)).mp ((hV i).mp hi).2
    exact ⟨d,hd',mem_filter.mpr ⟨hi,ho'⟩⟩
  refine (sum_congr rfl fun d h => ?_).trans
    ((card_biUnion hd).symm.trans (congrArg Finset.card he))
  rw [hf d h,Set.ncard_coe_finset]

end BandGap

end Directions
