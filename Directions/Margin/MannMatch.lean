module

public import Directions.Margin.MannDescent

/-!
# A nonzero part of a vanishing sum must meet another term
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

theorem ratio (hh : 0<h) (hf : ∀ i ∈ S, f i ∈ roots h)
    (a : ι → ℚ) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (hmin : ∀ T ⊆ S, T.Nonempty → (∑ i ∈ T, (a i:ℂ)*f i) = 0 → T=S)
    {i j : ι} (hi : i∈S) (hj : j∈S) :
    (f i / f j)^primorial S.card = 1 := by
  let T := S.filter fun x => f x ^ primorial S.card = f j ^ primorial S.card
  have he : T=S := hmin T (filter_subset ..) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    (fibres a hh le_rfl hf hz _)
  have hi' : i ∈ T := he.symm ▸ hi
  rw [div_pow,(mem_filter.mp hi').2,div_self (pow_ne_zero _ (unit_ne (roots_unit hh (hf j hj))))]

theorem match_out (a : ι → ℚ) (hh : 0<h) (hs : S.card ≤ L)
    (hf : ∀ i ∈ S, f i ∈ roots h) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (ht : T ⊆ S) (hn : ∑ i ∈ T, (a i:ℂ)*f i ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ f i/f j ∈ roots (primorial L) := by
  let φ := fun i => f i^primorial L
  by_contra! he
  apply hn
  rw [←sum_fiberwise_of_maps_to (g:=φ) (t:=T.image φ)
      (fun i hi => mem_image_of_mem φ hi)]
  refine sum_eq_zero fun z hz' => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
  have hEq : T.filter (fun j => φ j=φ i) = S.filter (fun j => φ j=φ i) := by
    apply Subset.antisymm (filter_subset_filter _ ht)
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨by_contra fun h => he i hi j hj h ?_,hx⟩
    unfold φ at hx
    rw [mem_roots (primorial_pos L),div_pow,←hx,
      div_self (pow_ne_zero _ (unit_ne (roots_unit hh (hf j hj))))]
  rw [hEq]
  exact fibres a hh hs hf hz _

end Mann

end Directions
