module

public import Directions.NearMinimum.RidgeRowsDefect

/-!
# An interval of budgets with constant capacity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {k d D n K : ℕ}

def gapThreshold (D : ℕ) := max (capacityLimit D) (3*(D+1)+40)

theorem complete_triangle_step (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hD : 2≤D) (hn : gapThreshold D < P.card)
    (hc : (observations I T (available P T)).card+4 ≤ D*P.card) :
    I.card ≤ (D-1)*P.card := by
  by_contra! hr
  have cfg : Config P I T := ⟨hp,ht,hi⟩
  have ha : P.card ≤ 1*I.card := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0<D-1)).trans hr.le
  obtain ⟨hn,hq⟩ := max_lt_iff.mp hn
  obtain ⟨F,g⟩ := cfg.whole (by omega : 0<D) (by decide : 0<1) ha hr.le
    (le_trans (Nat.le_add_right _ 4) hc) (lt_of_le_of_lt (le_max_left ..) hn)
  have he := card_image_of_injective P F.injective
  have hs : Board.Last (P.image F) I D := by rw [Board.Last,he];exact ⟨hq,hr⟩
  have hc' : (colors (P.image F) I (transform F T)).card < D*(P.image F).card := by
    rw [color_move,←size,he]
    change (data P I T).card+4 ≤ _ at hc
    omega
  have hw : D*(P.image F).card ≤ (colors (P.image F) I (transform F T)).card+3 := by
    obtain ⟨f,hf,hx,_⟩ := g.standard
    rcases hf with rfl|rfl|rfl
    · exact Board.three_gap g.cfg (Duo.circle hx) square_bound_units hs hc'
    · exact Board.three_gap g.cfg (Duo.para hx) Board.square_add hs hc'
    exact Board.three_gap g.cfg (Duo.hyper hx) Board.square_real hs hc'
  rw [color_move,←size,he] at hw
  change (data P I T).card+4 ≤ _ at hc
  omega

theorem complete_triangle_plateau (hD : 2≤D) (hn : gapThreshold D < n)
    (hl : (D-1)*n ≤ K) (hh : K+4 ≤ D*n) :
    IsGreatest (feasibleRows n K) ((D-1)*n) := by
  constructor
  · have hp := (max_lt_iff.mp hn).2
    obtain ⟨I,T,cfg,hi,hc⟩ := OrbitTable.attain (by omega : 7≤n)
      (by omega : D-1+2≤n)
    exact ⟨_,I,T,card_roots (by omega),cfg,hi,hc.le.trans hl⟩
  rintro r ⟨P,I,T,hp,cfg,hi,hc⟩
  subst n r
  exact complete_triangle_step cfg.gen cfg.proper cfg.unique hD hn
    ((Nat.add_le_add_right hc 4).trans hh)

end Directions
