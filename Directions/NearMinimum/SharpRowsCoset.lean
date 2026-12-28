module

public import Directions.NearMinimum.SharpRowsForced

/-!
# Recovering the ambient subgroup of an extremal configuration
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

theorem no_overlap (ha : a' ∈ starts c I T e₀) (hm : m' ∉ points c) :
    a'*m'/(a'*a') ∉ three e₀ := by
  intro h
  have ht := valid cfg c ha _ h
  apply hm
  rwa [mul_div_mul_left_eq_div,div_mul_cancel] at ht

theorem forced_size (hsq : SquareBound G) (hg : IsFiniteSubgroup H')
    (hx : points c ⊆ H') (ht : H'.card ≤ P.card+2) (hd : 2≤D)
    (hk : 1≤k) (hl : k≤3) (hs : Last P I D)
    (hc : (colors P I T).card+k ≤ D*P.card)
    (hr : topRows P.card D k ≤ I.card) :
    H'.card=P.card+puncture P.card D k := by
  have hc' : (colors P I T).card < D*P.card := by omega
  obtain ⟨e,he,_,hh⟩ := short_class cfg c hsq hs hc'
  have hv := vacancies cfg c hsq hg hx ht hd hs hc he hh
  have ha : starts c I T e ⊆ H' := (starts_sub cfg c).trans hx
  have h₁ : H'.card=P.card+(H' \ points c).card := by
    rw [add_comm,←points_size c,card_sdiff_add_card_eq_card hx]
  have h₂ : Disjoint (starts c I T e) (H' \ points c) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (starts_sub cfg c h)
  apply h₁.trans
  apply congrArg (P.card+·)
  apply puncture_forced hg hsq ha (started c he) (effective cfg c he)
    (effective_sub cfg c hg hx he) (three_one e) (by have := hs.1; omega)
    hd hk hl h₁ (by omega) h₂ hv (misses hg ha (supports cfg c e))
    (fun _ h _ h' => no_overlap cfg c h (mem_sdiff.mp h').2)
  apply hr.trans
  rw [starts_size cfg,row_sum c I T,←add_sum_erase _ _ he, add_comm]
  apply Nat.add_le_add_right
  rw [←exact_labels cfg c hs hc'.le,←card_erase_of_mem he]
  exact sum_le_card_nsmul _ _ _ fun _ h => other_count cfg c hg hx (mem_of_mem_erase h)

theorem extremal_coset (hsq : SquareBound G) (hd : 2≤D) (hk : 1≤k) (hl : k≤3)
    (hs : Last P I D) (hc : (colors P I T).card+k ≤ D*P.card)
    (hr : topRows P.card D k ≤ I.card) :
    ∃ (H : Finset G) (z : G), IsFiniteSubgroup H ∧
      H.card=P.card+puncture P.card D k ∧ points c ⊆ translate z H := by
  have hc' : (colors P I T).card < D*P.card := by omega
  obtain ⟨e,he,_,hh⟩ := short_class cfg c hsq hs hc'
  obtain ⟨e',he',hh'⟩ := almost_full cfg c hd hs hc' he
  have h₁ := other_large cfg c hs hc'.le he he'
  have h₂ := hs.1
  obtain ⟨H,Y,h⟩ := orbit_hull cfg c hsq (s:=2) (by omega) hh'
  have h₃ := h.wide
  have h₄ := h.size
  have h₅ := card_le_card h.sub
  rw [starts_size cfg] at h₃
  rw [products_size cfg] at h₄
  rw [points_size] at h₅
  have ht := Nat.eq_of_dvd_of_lt_two_mul (by omega) h.divisible (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<Y.card by omega)
  have hu := recenter h ht hz
  refine ⟨H,z,h.group,forced_size cfg _ hsq h.group hu (by omega) hd hk hl hs hc hr,?_⟩
  intro t ht'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
  exact shifted.mpr (hu (mem_image_of_mem _ hx))


end Board

end CompleteViews

end Directions
