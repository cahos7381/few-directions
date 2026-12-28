module

public import Directions.NearMinimum.GapRowsTotal
public import Directions.NearMinimum.TriangleGap

/-!
# The three exceptional budgets at the top of a step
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

def topRows (n D k : ℕ) := (D-1)*n+Board.extra n D k

theorem three_upper (cfg : Config P I T) (hD : 2≤D) (hk : 1≤k) (hl : k≤3)
    (hn : gapThreshold D < P.card) (hc : (data P I T).card+k ≤ D*P.card) :
    I.card ≤ topRows P.card D k := by
  by_cases hr : I.card ≤ (D-1)*P.card
  · exact hr.trans (Nat.le_add_right ..)
  push Not at hr
  have ha : P.card ≤ 1*I.card := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0<D-1)).trans hr.le
  obtain ⟨hn,hq⟩ := max_lt_iff.mp hn
  obtain ⟨F,g⟩ := cfg.whole (by omega : 0<D) (by decide : 0<1) ha hr.le
    (by omega : (data P I T).card ≤ D*P.card) (lt_of_le_of_lt (le_max_left ..) hn)
  have he := card_image_of_injective P F.injective
  have hs : Board.Last (P.image F) I D := by rw [Board.Last,he];exact ⟨hq,hr⟩
  have hc' : (colors (P.image F) I (transform F T)).card+k ≤ D*(P.image F).card := by
    rwa [color_move,←size,he]
  rw [←he]
  obtain ⟨f,hf,hx,_⟩ := g.standard
  rcases hf with rfl|rfl|rfl
  · exact Board.last_three g.cfg (Duo.circle hx) square_bound_units hD hk hl hs hc'
  · exact Board.last_three g.cfg (Duo.para hx) Board.square_add hD hk hl hs hc'
  exact Board.last_three g.cfg (Duo.hyper hx) Board.square_real hD hk hl hs hc'

end CompleteViews

end Directions
