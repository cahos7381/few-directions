module

public import Directions.Conic.SpinWide
public import Directions.NearMinimum.RateRowsWang

/-!
# Consecutive reflections and the lower bound for an absent diagonal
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

theorem has_all (hu : ∀ z∈coords A, ‖z‖=1) (hm : (restricted A).card+5≤2*A.card) :
    A*A=restricted A := by
  refine Subset.antisymm ?_ (restricted_subset _)
  intro v hv
  by_contra he
  have := (CompleteViews.Rates.circle_missing hu ⟨v,mem_sdiff.mpr ⟨hv,he⟩⟩).1
  omega

theorem n_lower (hP : Regular P) (hn : 3≤P.card) : P.card≤(lines P).card := by
  have h := lower hP
  have hh {x : ℂ} {j : ℕ} (hx : x∈holes P j) (hj : j<(lines P).card) :
      P.card≤(lines P).card := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have heq := active_card hP hx (card_image_le.trans_eq (card_lines P).symm)
    have hi : (range (lines P).card).filter (fun i => active P i x) ⊂
        range (lines P).card :=
      ⟨filter_subset ..,fun ht => he (mem_filter.mp (ht (mem_range.mpr hj))).2⟩
    have hl := card_lt_card hi
    rw [card_range] at hl
    omega
  obtain ⟨x,hx,hx'⟩ := P.exists_min_image (place P (0+1)) (card_pos.mp (by omega))
  rcases uncovered hP hx hx' with he|he <;> exact hh he (by omega)

theorem group_wide (hP : Regular P) (hs : coords A⊆P.image F)
    (hu : ∀ z∈coords A, ‖z‖=1) (h₁ : 1∈A)
    (hm : (lines P).card + vacancies P i + 4*(P.card-A.card) < 2*P.card)
    (hl : (lines P).card+2*(P.card-A.card)+5≤2*P.card) :
    IsFiniteSubgroup (A/A) ∧ (A/A).card+2<2*A.card := by
  have hh := n_lower hP (by omega)
  unfold vacancies at hm
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  have he : (restricted A).card ≤ (lines P).card := by
    rw [←card_codes_units hu,card_lines,←card_codes_affine F P]
    exact card_le_card (codes_mono hs)
  have hb' := has_all hu (by omega)
  have h₂ := defect_le hP ha hs hu
  have h₃ := defect_le hP hb hs hu
  have hw : Wide A (label F a) (label F b) := by
    unfold Wide;rw [hb'];omega
  have hd := hw.track
  have ht := hw.order
  rw [hb'] at ht
  exact ⟨hd.group h₁ (hd.drift hP hs hu ha hb),by omega⟩

end Turn

end Directions
