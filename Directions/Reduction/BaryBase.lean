module

public import Directions.Reduction.BaryBudget

/-!
# Cubic coefficients with a protected set of endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem split (hs : A ⊆ S) (h : A ≠ S) :
    ∃ a T, T ⊂ S ∧ A ⊆ T ∧ a ∉ T ∧ S = insert a T := by
  obtain ⟨a,ha,hn⟩ := (ssubset_iff_of_subset hs).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hs,h⟩)
  refine ⟨a,S.erase a,erase_ssubset ha,?_,notMem_erase _ _,(insert_erase ha).symm⟩
  intro x hx
  exact mem_erase.mpr ⟨fun e => hn (e ▸ hx),hs hx⟩

theorem first_after (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (hc : inside P A D) (ha : A.card+k = r+2*D.card)
    (hs : A ⊆ S) (hk : j+S.card = r+2*D.card) :
    mix P S j = mix P A k := by
  induction S using Finset.strongInductionOn generalizing j with
  | _ U ih =>
    by_cases hh : A = U
    · subst U; rw [show j=k by omega]
    obtain ⟨a,S,hl,hs',ha',he⟩ := split hs hh
    have hi := ih S hl (j:=j+1) hs'
    rw [he] at hk ⊢
    rw [card_insert_of_notMem ha'] at hk
    have hc' : inside P S D := fun u hu => (hc u hu).trans hs'
    rw [next _ ha',shifted hp hr hd hc' (j:=j) (by omega),mul_zero,sub_zero,hi (by omega)]

theorem second_after (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (hc : inside P A D) (ha : A.card+k = r+2*D.card)
    (hs : A ⊆ S) (hk : j+S.card = r+2*D.card+1) :
    mix P S j + total S * mix P A k = mix P A (k+1) + total A * mix P A k := by
  induction S using Finset.strongInductionOn generalizing j with
  | _ U ih =>
    by_cases hh : A = U
    · subst U; rw [show j=k+1 by omega]
    obtain ⟨a,S,hl,hs',ha',he⟩ := split hs hh
    have hi := ih S hl (j:=j+1) hs'
    rw [he] at hk ⊢
    rw [card_insert_of_notMem ha'] at hk
    rw [next _ ha',first_after hp hr hd hc ha hs' (j:=j) (by omega),← hi (by omega),
      total,total,sum_insert ha']
    ring

end Bary

end Directions
