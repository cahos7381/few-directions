module

public import Lift30.Background.Structure.FourSweepOutside

/-!
# A lower bound for vacancies even with missing square labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u s : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


theorem Shell.six (o : Shell A H X) (hh : 2<H.card) : 6≤H.card := by
  have ht := o.two
  obtain ⟨a,ha,b,hb,he⟩ := one_lt_card.mp (by omega : 1<(missing A).card)
  obtain ⟨-,ho,hl,hd⟩ := o.exceptional_ratio hh ha hb he
  have h := o.gap_exact
  by_contra! hv
  rw [show H.card=2^2 by omega] at hd
  exact hl.ne' (((Nat.coprime_two_right.mpr ho).pow_right 2).eq_one_of_dvd hd)

theorem Shell.loss (o : Shell A H X) (hh : 2<H.card) (hp : H.card<X.card)
    (hc : Crosses (restricted A) s (t/s)) :
    H.card≤(defect A s).card+(defect A t).card := by
  by_contra! h
  have hu := (starts_bound A s t).trans_lt h
  have hv : (starts A (t/s)⁻¹).card<H.card := by
    rw [inv_div]
    exact (starts_bound A t s).trans_lt (by omega)
  obtain ⟨z,hz⟩ := o.misses
  obtain ⟨x,hx,rfl⟩ := exists_square_of_missing hz
  have hl : (outer X H x).card=X.card-H.card := by
    rw [outer,card_sdiff_of_subset (o.orbit (o.contain hx)),card_translate]
  have hne : (outer X H x).Nonempty := card_pos.mp (by omega)
  have hb : X.card≤(outer X H x).card := by
    apply card_le_card_of_injOn (fun z => s/z) _ (div_right_injective.injOn)
    intro a ha
    have hs : s∈translate a (outer X H x) := by
      apply hc _ (o.outer_product hh hx hz ha) (hne.image _)
      intro u hm
      obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hm
      rw [mul_div_assoc]
      exact mem_translate (o.cyclic hx hz hu hv hy)
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hs
    change a*y/a∈outer X H x
    rwa [mul_div_cancel_left]
  omega

end Turn.Critical

end Directions
