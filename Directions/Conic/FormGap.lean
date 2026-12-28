module

public import Directions.Conic.FormRound

/-!
# The cross interval has full length, leaving at most one spare label
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Model.cross_long (o : Model A g c p q) (hs : Split g c p q) :
    Distinct g (p+q-1) := by
  have hv := o.no_round hs
  have hl := o.len
  have hq := o.short
  have he := o.lower
  intro i hi ht hg
  have hd : Disjoint (innerRun g 1 p) (innerRun g c q) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j,-,-,hj⟩ := mem_first.mp hz
    obtain ⟨k,-,-,hk⟩ := mem_innerRun.mp hz'
    exact o.no_square_period hi (by omega) hg (hj.trans hk.symm)
  let Y := tile g c (2*p-2)
  have hy : Y⊆tile g c (p+q-1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_tile.mp hx
    have := o.upper
    exact mem_tile.mpr ⟨_,by omega,rfl⟩
  have hh := o.budget
  have hu := card_le_card (union_subset (hy.trans hh.middle) (union_subset hh.left hh.right))
  rw [card_union_of_disjoint (Disjoint.mono_left hy hs),card_union_of_disjoint hd] at hu
  have hyc : Y.card=2*p-2 := tile_size hv o.nz o.cnz le_rfl
  rw [hyc,innerRun,innerRun,tile_size hv o.nz (by simpa using o.nz) (by omega),
    tile_size hv o.nz (mul_ne_zero (pow_ne_zero _ o.cnz) o.nz) (by omega)] at hu
  have := o.bound
  omega

theorem Model.spare (o : Model A g c p q) (hs : Split g c p q) :
    (innerRun g c q \ innerRun g 1 p).card + (2*p-3) ≤ p+q-2 := by
  have h₁ := o.cross_long hs
  have hl := o.len
  have hq := o.short
  have he := o.upper
  have h := o.budget
  have hu := card_le_card (union_subset h.middle (union_subset h.left h.right))
  rw [card_union_of_disjoint hs,tile_size h₁ o.nz o.cnz le_rfl] at hu
  have ht := card_sdiff_add_card_eq_card
    (show innerRun g 1 p ⊆ innerRun g 1 p ∪ innerRun g c q from subset_union_left)
  have hx : (innerRun g 1 p ∪ innerRun g c q) \ innerRun g 1 p =
      innerRun g c q \ innerRun g 1 p := by ext z;simp
  have hc : (innerRun g 1 p).card=2*p-3 :=
    tile_size h₁ o.nz (by simpa using o.nz) (by omega)
  rw [hx,hc] at ht
  have := o.bound
  omega

end Turn.Shapes

end Directions
