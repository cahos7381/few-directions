module

public import Directions.NearMinimum.ShortRowsCharge

/-!
# If the exterior point bound is attained the rows come in pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem equal_loss (h : Hub P X I T s) (hp : p ∈ P \ X)
    (hr : s+2 ≤ I.card) (hi : i ∈ I) :
    (twins I T i).card = 2 ∧
    column (I \ twins I T i) T p = colors P I T \ base P (T i) := by
  obtain ⟨hs,he⟩ := c₀.excess h hp hi
  have ht := c₀.allowance hi
  have hh := card_sdiff_add_card_eq_card (show twins I T i ⊆ I from filter_subset ..)
  have h₁ := c₀.twins_le hi
  have h₂ := card_le_card hs
  exact ⟨by omega,eq_of_subset_of_card_le hs (by omega)⟩

theorem equal_pair (h : Hub P X I T s) (hp : p ∈ P \ X) (hr : s+2 ≤ I.card) (hi : i ∈ I) :
    ∃ j ∈ I, i≠j ∧ sides (T i)=sides (T j) ∧ base P (T i)=base P (T j) := by
  obtain ⟨hl,hu⟩ := c₀.equal_loss h hp hr hi
  obtain ⟨j,hj,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset ℕ).card < (twins I T i).card by rw [card_singleton,hl];decide)
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have he : twins I T j=twins I T i := by simp only [twins,hj']
  have hs := (c₀.equal_loss h hp hr hj).2
  rw [he,hu] at hs
  refine ⟨j,hj,Ne.symm (mt mem_singleton.mpr hne),hj'.symm,?_⟩
  have h' := congrArg (fun B => colors P I T \ B) hs
  simpa only [Finset.sdiff_sdiff_eq_self (pair_sub i hi),Finset.sdiff_sdiff_eq_self (pair_sub j hj)] using h'

end Narrow

end CompleteViews

end Directions
