module

public import Directions.Reduction.HermiteCharge

/-!
# A supporting edge with nonzero charge, and row moments
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

theorem support (hp : Regular P) (hn : 3 ≤ P.card) :
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      ∀ z ∈ (P.erase x).erase y, level (slope x y) x < level (slope x y) z := by
  obtain ⟨x,hx,h⟩ := exists_min_image P Complex.re (card_pos.mp (by omega))
  have hn' : (P.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx];omega)
  obtain ⟨y,hy,hm⟩ := exists_max_image _ (slope x) hn'
  obtain ⟨hne,hy'⟩ := mem_erase.mp hy
  refine ⟨x,hx,y,hy',hne.symm,?_⟩
  intro z hz
  obtain ⟨hzy,hz'⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz''⟩ := mem_erase.mp hz'
  have hl := hp.re_ne hx hz'' hzx.symm
  have hc : slope x z < slope x y := (hm z hz').lt_of_ne
    (fun e => hzy (slope_injective hp hx hz' hy e))
  apply sub_neg.mp
  rw [level,level,← eval_sub,track_sub hl,eval_mul,eval_C,eval_sub,eval_X,eval_C]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ((h z hz'').lt_of_ne hl)) (sub_pos.mpr hc)

theorem witness (hp : Regular P) (hq : Table P Q) (hn : 3 ≤ P.card) :
    ∃ t ∈ slopeSet P, ∃ x ∈ P, flux P Q t x ≠ 0 := by
  obtain ⟨x,hx,y,hy,hne,hl⟩ := support hp hn
  exact ⟨_,seen_sub hx (ray_mem hy hne),x,hx,(flow_ne hp hq hx hy hne rfl).mpr
    (one_side hn (Or.inr hl))⟩

end Hermite

end Directions
