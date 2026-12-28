module

public import Directions.Reduction.PlexMoments

/-!
# A rival projection after excluding an arbitrary set of nodes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Plex

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A T : Finset ℂ} {x y z p q a b t v : ℂ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℂ[X]} {Q R : ℝ[X][X]}

theorem rival_base {f : ℂ → ℂ} (hx : x ∈ S)
    (he : ∑ y ∈ S, f y = 0) (hn : f x ≠ 0) :
    ∃ y ∈ S.erase x, ‖f x‖ ≤ ((S.erase x).card : ℝ) * ‖f y‖ := by
  rw [← sum_erase_add _ _ hx] at he
  have ha : (S.erase x).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,zero_add] at he
    exact hn he
  obtain ⟨y,hy,hl⟩ := maximal f ha
  rw [eq_neg_of_add_eq_zero_left he,norm_neg] at hl
  exact ⟨y,hy,hl⟩

theorem rival (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hx : x ∈ P \ A) (hs : 2*(lines P).card+3+A.card < 3*P.card) :
    ∃ y ∈ (P \ A).erase x,
      ‖jac P t y‖^3 * ‖gapsAt A t (project t x)‖ ≤
       (((P \ A).erase x).card:ℝ) * ‖jac P t x‖^3 * ‖gapsAt A t (project t y)‖ := by
  have hx' := (mem_sdiff.mp hx).2
  have hj : gapsAt A t (project t x) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a ha
    exact sub_ne_zero.mpr (fun e => hx' ((injective ht e).symm ▸ ha))
  obtain ⟨y,hy,h⟩ := rival_base hx (roots hp hq ht hs)
    (div_ne_zero hj (pow_ne_zero _ (jac_ne ht _ _)))
  refine ⟨y,hy,?_⟩
  have h₁ := norm_pos_iff.mpr (jac_ne ht P x)
  have h₂ := norm_pos_iff.mpr (jac_ne ht P y)
  rw [norm_div,norm_div,norm_pow,norm_pow] at h
  field_simp at h
  linarith only [h]

theorem pair (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hx : x ∈ P) (hs : 2*(lines P).card+3 < 3*P.card) :
    ∃ y ∈ P.erase x, ‖jac P t y‖^3 ≤ ((P.card-1:ℕ):ℝ) * ‖jac P t x‖^3 := by
  simpa [gapsAt,card_erase_of_mem hx] using rival hp hq ht
    (x:=x) (A:=∅) (by simpa using hx) (by simpa using hs)

end Plex

end Directions
