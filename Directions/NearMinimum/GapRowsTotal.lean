module

public import Directions.NearMinimum.GapRowsAdmissible

/-!
# Budget for the sole short class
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
variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem vacancies (hsq : SquareBound G) (hg : IsFiniteSubgroup H')
    (hx : points c ⊆ H') (ht : H'.card ≤ P.card+2) (hd : 2≤D) (hs : Last P I D)
    (hc : (colors P I T).card+k ≤ D*P.card)
    (he : e₀ ∈ labels c I T) (he₀ : (flock c I T e₀).card<18) :
    D*(H' \ points c).card+k ≤ (H' \ products c I T e₀).card := by
  have hc' : (colors P I T).card ≤ D*P.card := by omega
  have hh : ((labels c I T).erase e₀).card=D-1 := by
    rw [card_erase_of_mem he,exact_labels cfg c hs hc']
  have h₁ : (D-1)*H'.card ≤ ∑ e ∈ (labels c I T).erase e₀, (bucket c I T e).card := by
    rw [←hh,←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ h => other_charge cfg c hsq hg hx ht hs hc' he he₀ h
  have h₂ : H'.card+(D-1)*H'.card=D*P.card+D*(H' \ points c).card := by
    rw [add_comm,←add_one_mul,Nat.sub_add_cancel (by omega),←mul_add,add_comm P.card,
      ←points_size c,card_sdiff_add_card_eq_card hx]
  have h₃ := card_sdiff_add_card_inter H' (products c I T e₀)
  have h₄ := card_le_card (inter_subset_right (s₁:=H') (s₂:=products c I T e₀))
  rw [products_size cfg] at h₄
  rw [color_sum cfg c,←add_sum_erase _ _ he] at hc
  omega

theorem together (hsq : SquareBound G) (hg : IsFiniteSubgroup H')
    (hx : points c ⊆ H') (ht : H'.card ≤ P.card+2) (hd : 2≤D)
    (hk : 1≤k) (hl : k≤3) (hs : Last P I D)
    (hc : (colors P I T).card+k ≤ D*P.card) :
    I.card ≤ (D-1)*P.card+extra P.card D k := by
  have hc' : (colors P I T).card < D*P.card := by omega
  obtain ⟨e,he,_,hh⟩ := short_class cfg c hsq hs hc'
  have hv := vacancies cfg c hsq hg hx ht hd hs hc he hh
  have ha : starts c I T e ⊆ H' := (starts_sub cfg c).trans hx
  have h₁ : H'.card=P.card+(H' \ points c).card := by
    rw [add_comm,←points_size c,card_sdiff_add_card_eq_card hx]
  have h₂ : Disjoint (starts c I T e) (H' \ points c) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (starts_sub cfg c h)
  have hu := allowance hg hsq ha (started c he) (effective cfg c he)
    (effective_sub cfg c hg hx he) (three_one e) (by have := hs.1; omega : 3≤P.card)
    hd hk hl h₁ (by omega) h₂ hv (misses hg ha (supports cfg c e))
  rw [starts_size cfg] at hu
  apply le_trans _ hu
  rw [row_sum c I T,←add_sum_erase _ _ he, add_comm]
  apply Nat.add_le_add_right
  rw [←exact_labels cfg c hs hc'.le,←card_erase_of_mem he]
  exact sum_le_card_nsmul _ _ _ fun _ h => other_count cfg c hg hx (mem_of_mem_erase h)

include c in
theorem last_three (hsq : SquareBound G) (hd : 2≤D) (hk : 1≤k) (hl : k≤3)
    (hs : Last P I D) (hc : (colors P I T).card+k ≤ D*P.card) :
    I.card ≤ (D-1)*P.card+extra P.card D k := by
  obtain ⟨c',_,hg,hx,ht⟩ := seated cfg c hsq hd hs (by omega)
  exact together cfg c' hsq hg hx ht hd hk hl hs hc


end Board

end CompleteViews

end Directions
