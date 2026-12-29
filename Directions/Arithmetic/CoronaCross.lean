module

public import Directions.Arithmetic.CoronaFolds

/-!
# The unique diagonal estimate for two nested sets and an arbitrary target
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


open Bajnok Approximation

/-- Transfer only Wang's unique representation case to the circle.
The restricted cross-products may be placed in any common target B. -/
theorem nested (hu : UnitSet (coords A)) (hs : T⊆A) (hz : c∈T)
    (huniq : ∀ x∈A, ∀ y∈T, x*y=c*c → x=c ∧ y=c)
    (ht : ∀ x∈A, ∀ y∈T, x≠y → x*y∈B) :
    A.card+T.card≤B.card+3 := by
  obtain ⟨N,hN,f,hi,hm⟩ := finite_image hu
  let : NeZero N := ⟨hN.ne'⟩
  have hia : Set.InjOn f A := hi.mono (coe_subset.mpr (subset_union_left ..))
  have hip : Set.InjOn f (↑(A*A) : Set ℂˣ) := hi.mono (coe_subset.mpr (subset_union_right ..))
  have hh : UniqueAt (A.image f) (T.image f) (f c) := by
    refine ⟨mem_image_of_mem f (hs hz),mem_image_of_mem f hz,?_⟩
    intro x hx y hy he
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have h := hip (mul_mem_mul hu' (hs hv)) (mul_mem_mul (hs hz) (hs hz))
      ((hm _ hu' _ (hs hv)).trans (he.trans (hm _ (hs hz) _ (hs hz)).symm))
    obtain ⟨rfl,rfl⟩ := huniq _ hu' _ hv h
    exact ⟨rfl,rfl⟩
  have hw : wedge (A.image f) (T.image f) ⊆ B.image f := by
    intro t ht'
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_wedge.mp ht'
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,ht _ hu' _ hv (ne_of_apply_ne f hn),hm _ hu' _ (hs hv)⟩
  have hc := diagonal_bound hh
  rw [card_image_of_injOn hia,card_image_of_injOn (hia.mono (coe_subset.mpr hs))] at hc
  exact hc.trans (Nat.add_le_add_right ((card_le_card hw).trans card_image_le) _)

structure EdgeCase (A : Finset ℂˣ) : Prop where
  unit : UnitSet (coords A)
  size : (restricted A).card+4=2*A.card
  misses : (missing A).Nonempty

namespace EdgeCase
variable (e : EdgeCase A)
include e

theorem paired (hx : x∈A) (hm : x*x∈missing A) : -x∈A := by
  by_contra hn
  have hb := Approximation.circle_bound e.unit hx (by
    intro y hy z hz he
    have ht := eq_of_missing hy hz (show y*z∈missing A by rwa [he])
    subst z
    have hh := (sq_choice he).resolve_right (fun hw => hn (hw ▸ hy))
    exact ⟨hh,hh⟩)
  have := e.size
  omega

theorem opposite (hm : z∈missing A) : -z∈restricted A := by
  obtain ⟨x,hx,rfl⟩ := exists_square_of_missing hm
  rw [←neg_mul]
  exact mul_mem_restricted (e.paired hx hm) hx (neg_diff _)

end EdgeCase

end Turn.Critical

end Directions
