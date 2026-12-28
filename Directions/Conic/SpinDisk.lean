module

public import Directions.Conic.SpinParity

/-!
# Completing the circular part to a single regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

def vacancies (P : Finset ℂ) (i : ℕ) :=
  (holes P i).card+(holes P (i+1)).card

theorem lower (hP : Regular P) : P.card ≤ (lines P).card+1 := by
  rcases P.eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  have hh := active_card hP hp (card_image_le.trans_eq (card_lines P).symm)
  have hl := card_filter_le (range (lines P).card) (fun i => active P i p)
  rw [card_range] at hl
  omega

theorem circle_group (hP : Regular P) (hs : coords A⊆P.image F)
    (hu : ∀ z∈coords A, ‖z‖=1) (h₁ : 1∈A)
    (hm : (lines P).card + vacancies P i + 4*(P.card-A.card) + 2 < 2*P.card) :
    IsFiniteSubgroup (A/A) ∧ (A/A).card+2<2*A.card := by
  have hh := lower hP
  unfold vacancies at hm
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  have hl : i+1<(lines P).card := by
    obtain ⟨p,q,hp,-⟩ := hb
    exact hp.bound.trans_le (card_image_le.trans_eq (card_lines P).symm)
  have he : (restricted A).card ≤ (lines P).card := by
    rw [←card_codes_units hu,card_lines,←card_codes_affine F P]
    exact card_le_card (codes_mono hs)
  have h₂ := defect_le hP ha hs hu
  have h₃ := defect_le hP hb hs hu
  have hd : DensePair A (label F a) (label F b) := by
    unfold DensePair;omega
  have hr := drift hP hs hu ha hb hd
  obtain ⟨j,hj⟩ := even_steps hP i
  obtain ⟨k,hk⟩ := even_steps hP (i+1)
  refine ⟨hd.group h₁ hr,?_⟩
  by_cases hv : (holes P i).card+(holes P (i+1)).card+2*(P.card-A.card)≤1
  · have hl := card_le_card (hd.cover h₁ hr (by omega) (by omega))
    omega
  have hc := hd.count square_bound_units (by omega) (by omega)
  omega

theorem circle_one (hP : Regular P) (hs : V⊆P.image F)
    (hu : ∀ z∈V, ‖z‖=1) (h₁ : 1∈V)
    (hm : (lines P).card + vacancies P i + 4*(P.card-V.card) + 2 < 2*P.card) :
    ∃ h, 0<h ∧ OneLayer V h := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  have ha : (1:ℂˣ)∈A := mem_coords.mp h₁
  rw [card_coords] at hm
  obtain ⟨hg,hl⟩ := circle_group hP hs hu ha hm
  have hd := card_pos.mpr hg.nonempty
  have hb : A⊆A/A := fun x hx => by simpa using div_mem_div hx ha
  exact ⟨_,hd,OneLayer.of_dense hd ((coords_mono hb).trans_eq hg.coords_eq_roots) (by simpa)⟩

end Turn

end Directions
