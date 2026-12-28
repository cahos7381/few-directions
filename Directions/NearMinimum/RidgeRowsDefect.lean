module

public import Directions.NearMinimum.TriangleRigidity

/-!
# At most one class can lose records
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

def Last (P : Finset ℂ) (I : Finset ℕ) (D : ℕ) :=
  3*(D+1)+40<P.card ∧ (D-1)*P.card < I.card

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem exact_labels (hs : Last P I D) (hc : (colors P I T).card ≤ D*P.card) :
    (labels c I T).card=D := by
  apply le_antisymm (labels_bound cfg c (by have := hs.1;omega) hc)
  by_contra! h
  exact hs.2.not_ge ((total_rows cfg c).trans
    (Nat.mul_le_mul_right P.card (show (labels c I T).card≤D-1 by omega)))

theorem short_class (hsq : SquareBound G) (hs : Last P I D)
    (hc : (colors P I T).card < D*P.card) :
    ∃ e ∈ labels c I T, (bucket c I T e).card<P.card ∧ (flock c I T e).card<18 := by
  have hh : ∃ e ∈ labels c I T, (bucket c I T e).card<P.card := by
    by_contra! h
    apply hc.not_ge
    rw [color_sum cfg c,←exact_labels cfg c hs hc.le,←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum h
  obtain ⟨e,he,hh⟩ := hh
  refine ⟨e,he,hh,?_⟩
  by_contra! hw
  have ht : 6*3 ≤ (starts c I T e).card := by rwa [starts_size cfg]
  have h₁ := ((supports cfg c e).cover hsq).size ht (by omega)
  rw [points_size,products_size cfg] at h₁
  exact hh.not_ge h₁

theorem other_large (hs : Last P I D) (hc : (colors P I T).card ≤ D*P.card)
    (he : e₀ ∈ labels c I T) {e : G × G} (he' : e ∈ (labels c I T).erase e₀) :
    P.card < (flock c I T e₀).card+(flock c I T e).card := by
  let S := (labels c I T).erase e₀
  have hh : S.card=D-1 := by rw [card_erase_of_mem he,exact_labels cfg c hs hc]
  have hw : I.card ≤ (flock c I T e₀).card+(flock c I T e).card+(S.erase e).card*P.card := by
    rw [row_sum c I T,←add_sum_erase _ _ he,←add_sum_erase _ _ he',←add_assoc]
    exact Nat.add_le_add_left (sum_le_card_nsmul _ _ _ (fun _ _ => flock_le cfg c _)) _
  have hl : (S.erase e).card*P.card+P.card=(D-1)*P.card := by
    rw [←add_one_mul,card_erase_add_one he',hh]
  have := hs.2
  omega

theorem other_full (hsq : SquareBound G) (hs : Last P I D)
    (hc : (colors P I T).card ≤ D*P.card) (he : e₀ ∈ labels c I T)
    (he₀ : (flock c I T e₀).card<18) {e : G × G} (he' : e ∈ (labels c I T).erase e₀) :
    P.card ≤ (bucket c I T e).card := by
  have hh := other_large cfg c hs hc he he'
  have ht : 6*3 ≤ (starts c I T e).card := by rw [starts_size cfg];have := hs.1;omega
  have h₁ := ((supports cfg c e).cover hsq).size ht (by omega)
  rwa [points_size,products_size cfg] at h₁

include c in
theorem three_gap (hsq : SquareBound G) (hs : Last P I D)
    (hc : (colors P I T).card < D*P.card) :
    D*P.card ≤ (colors P I T).card+3 := by
  obtain ⟨e,he,_,hh⟩ := short_class cfg c hsq hs hc
  have ht : (labels c I T).card*P.card ≤ (colors P I T).card+3 := by
    rw [color_sum cfg c,←add_sum_erase _ _ he,←card_erase_add_one he,add_one_mul]
    have h₁ := bucket_le cfg c he
    have h₂ : ((labels c I T).erase e).card*P.card ≤
        ∑ u ∈ (labels c I T).erase e, (bucket c I T u).card := by
      rw [←Nat.nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun _ hu => other_full cfg c hsq hs hc.le he hh hu)
    omega
  rwa [exact_labels cfg c hs hc.le] at ht


end Board

end CompleteViews

end Directions
