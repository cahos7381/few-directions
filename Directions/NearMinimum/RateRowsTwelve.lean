module

public import Directions.NearMinimum.RateRowsEnds

/-!
# The deficit twelve really occurs for a saturated shape
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

theorem covered_ends (hs : 2≤s) (hh : h+1=2*s) :
    ∃ Y⊆cyc (2*h), Y.card=2*s ∧ (restricted Y).card+4=2*Y.card ∧
      (Y*Y).card+2=2*Y.card := by
  obtain ⟨Z,hz,hc,a,b,ha,hb,hne,h₁,h₂⟩ := short_ends hs hh
  have hp : 0<h := by omega
  obtain ⟨Y,hy,_,he,ht⟩ := pull (by decide : 0<2) hp hz
  rw [hc] at ht
  have hm := ends_missing he ha h₁
  have hm' := ends_missing he hb h₂
  have hu : 1<(Directions.missing Y).card := one_lt_card.mpr ⟨_,hm,_,hm',hne⟩
  have hp' : 0<2*h := by omega
  have hb' := card_le_card ((mul_subset_mul hy hy).trans (cyc_group hp').mul_self.subset)
  rw [cyc_card hp'] at hb'
  have hl := circle_missing (cyc_unit hp' hy) ⟨_,hm⟩
  have h₃ := missing_card Y
  exact ⟨Y,hy,ht,by omega,by omega⟩

theorem dozen (hs : 2≤s) :
    ∃ P : Finset ℂ, P.card=6*s ∧ (lines P).card+6=2*P.card ∧
      exactCost P P.card (2*P.card-12) := by
  let h := 2*s-1
  have hp : 0<2*h := by unfold h;omega
  obtain ⟨Y,hy,hc,hr,hf⟩ := covered_ends hs (by unfold h;omega : h+1=2*s)
  have hp₃ : 0<3 := by decide
  obtain ⟨X,hx,o,he,ht⟩ := pull hp₃ hp hy
  have hu := cyc_unit (Nat.mul_pos hp₃ hp) hx
  have hh := cyc_card hp₃
  obtain ⟨e,he',hV⟩ := three_pool o.group hh
  have hx' : X.Nonempty := card_pos.mp (by omega)
  have f := pool_shape hx' o.group o.acts he'
  have hh' : FullShape X (scan X e) (cyc 3) (cyc 3) := by rwa [hV] at f
  have hk := three_cost o hh'
  rw [hh,he] at hk
  have hh'' := o.full_count
  rw [hh,he] at hh''
  have hb := table_recorded hx' hu (single_table hx' o.acts he' rfl)
  rw [one_mul,show (scan X e).card=2*X.card-12 by omega] at hb
  refine ⟨coords X,by rw [card_coords];omega,?_,by rwa [card_coords]⟩
  rw [card_lines,card_codes_units hu,full_for_restricted square_bound_units o hh.ge,card_coords]
  omega

end CompleteViews.Rates

end Directions
