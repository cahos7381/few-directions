module

public import Directions.NearMinimum.SharpRowsOne

/-!
# Products of the five missing elements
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
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

theorem product_shift (a : G) (V : Finset G) :
    (∏ x ∈ translate a V, x) = a^V.card * (∏ z ∈ V, z) := by
  unfold translate
  rw [prod_image (fun _ _ _ _ h => mul_left_cancel h),prod_mul_distrib,prod_const]

theorem two_identity (hm : M'.card=2) (hv : V'.card=3) (hq : 5≤Q'.card)
    (hw : Q' ⊆ translate a' M' ∪ translate (a'*a') V') :
    (∏ x ∈ Q', x) = (a'^4)*(a'^4) * ((∏ z ∈ M', z)*(∏ z ∈ V', z)) := by
  have he := fitted hv (by omega : M'.card+3≤Q'.card) hw
  have hd : Disjoint (translate a' M') (translate (a'*a') V') := by
    rw [←card_union_eq_card_add_card]
    exact le_antisymm (card_union_le _ _) (by rw [←he,card_translate,card_translate];omega)
  rw [he,prod_union hd,product_shift,product_shift,hm,hv]
  simp only [pow_succ,pow_zero]
  ac_rfl

theorem square_unique (hg : IsFiniteSubgroup H') (hn : ¬Even H'.card) (ha : a'∈H') (hb : b'∈H')
    (he : a'*a'=b'*b') : a'=b' :=
  by_contra fun h => hn (repeat_even hg ha hb h he)

theorem two_unique (hg : IsFiniteSubgroup H') (hn : ¬Even H'.card) (ha : A' ⊆ H')
    (hm : M'.card=2) (hv : V'.card=3) (hq : 5 ≤ Q'.card)
    (hw : ∀ x ∈ A', Q' ⊆ translate x M' ∪ translate (x*x) V') : A'.card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have h := mul_right_cancel ((two_identity hm hv hq (hw x hx)).symm.trans
    (two_identity hm hv hq (hw y hy)))
  have hp {x} (hx : x∈A') : x^4∈H' := by
    rw [show 4=2+2 by decide,pow_add,sq]
    exact hg.mul_mem (hg.mul_mem (ha hx) (ha hx)) (hg.mul_mem (ha hx) (ha hx))
  have he := square_unique hg hn (hp hx) (hp hy) h
  rw [show 4=2+2 by decide,pow_add,pow_add,sq,sq] at he
  exact square_unique hg hn (ha hx) (ha hy) (square_unique hg hn
    (hg.mul_mem (ha hx) (ha hx)) (hg.mul_mem (ha hy) (ha hy)) he)

end Board

end CompleteViews

end Directions
