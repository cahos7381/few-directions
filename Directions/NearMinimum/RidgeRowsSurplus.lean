module

public import Directions.NearMinimum.RidgeRowsPeriods

/-!
# Nineteen extra rows recover the palette of every class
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

def Ample (P : Finset ℂ) (I : Finset ℕ) (D : ℕ) :=
  3*(D+1)<P.card ∧ (D-1)*P.card+19≤I.card

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem label_eq (hs : Ample P I D) (hc : (colors P I T).card ≤ D*P.card) :
    (labels c I T).card=D := by
  apply le_antisymm (labels_bound cfg c hs.1 hc)
  by_contra! h
  have ht := (total_rows cfg c).trans
    (Nat.mul_le_mul_right P.card (show (labels c I T).card≤D-1 by omega))
  have := hs.2
  omega

theorem high (hs : Ample P I D) (hc : (colors P I T).card ≤ D*P.card)
    (he : e₀ ∈ labels c I T) : 19 ≤ (starts c I T e₀).card := by
  let S := labels c I T
  have ha : (S.erase e₀).card=D-1 := by rw [card_erase_of_mem he,label_eq cfg c hs hc]
  have ht : I.card ≤ (flock c I T e₀).card + (D-1)*P.card := by
    rw [row_sum c I T,←add_sum_erase _ _ he,←ha]
    exact Nat.add_le_add_left (sum_le_card_nsmul _ _ _ (fun e _ => flock_le cfg c e)) _
  rw [starts_size cfg]
  have := hs.2
  omega

theorem bucket_ge (hsq : SquareBound G) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) (he : e₀ ∈ labels c I T) :
    P.card ≤ (bucket c I T e₀).card := by
  have hl := high cfg c hs hc he
  rw [←points_size c,←products_size cfg]
  exact ((supports cfg c e₀).cover hsq).size (by omega) (by omega)

theorem full_bucket (hsq : SquareBound G) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) (he : e₀ ∈ labels c I T) :
    (products c I T e₀).card = P.card := by
  have ha {e} (h : e ∈ labels c I T) := bucket_ge cfg c hsq hs hc h
  rw [products_size cfg]
  apply le_antisymm _ (ha he)
  by_contra! h
  apply hc.not_gt
  rw [color_sum cfg c,←label_eq cfg c hs hc,←Nat.nsmul_eq_mul,←sum_const]
  exact sum_lt_sum (fun _ he => ha he) ⟨_,he,h⟩

theorem constant (hsq : SquareBound G) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) (he : e₀ ∈ labels c I T) :
    ∀ a ∈ starts c I T e₀, translate a (points c)=products c I T e₀ := by
  have h := full_bucket cfg c hsq hs hc he
  have hl := high cfg c hs hc he
  have hr := ((supports cfg c e₀).cover hsq).recover
    (s:=3) (by rw [points_size,h]) (by omega)
  intro a ha
  exact eq_of_subset_of_card_le ((translate_subset_mul ha).trans hr)
    (by rw [card_translate,points_size,h])


end Board

end CompleteViews

end Directions
