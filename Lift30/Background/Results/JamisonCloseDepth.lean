module

public import Lift30.Background.Rigidity.CloseDepthOdd

/-!
# A sharp obstruction from the ratio of the two missing directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Rim

/-- With more than one layer after projection, the order of the
ratio of the two missing labels is smaller than the vacancy count for
every consecutive pair in any affine presentation. -/
theorem jamison_depth_bound {a b : ℂ} (e : Border S N)
    (ha : a∈absent S N) (hb : b∈absent S N) (hne : a≠b)
    (hl : 2*orderOf (b/a)<N) (h : Attained S j) :
    orderOf (b/a)<j := by
  obtain ⟨x,hx,rfl⟩ := e.owner ha
  obtain ⟨r,d,he,f⟩ := e.normalize hx ha hb hne
  rw [←f.step.eq_orderOf] at hl ⊢
  have hr : 1<r := by
    by_contra! h'
    rw [show r=1 by have := f.width;omega,mul_one] at he
    omega
  apply f.vacancy_bound hr
  obtain ⟨P,L,i,hL,hx',hv⟩ := h
  rw [shift_rotate (inv_ne_zero (unit_ne (e.unit _ hx))),←hL,image_image]
  exact ⟨P,L.trans (Symmetry.rotation x⁻¹),i,rfl,hx',hv⟩

theorem jamison_four_depth (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hm : (lines P).card+4=2*P.card)
    (hv : vacancies P i≤4) (hf : ¬FitsOrder P (lines P).card) :
    (Even P.card ∧ ∃ z : ℂ, ∀ x∈P, 2*z-x∈P) ∨
      (vacancies P i=4 ∧ ExactOrder P (2*P.card-2) ∧
        ∃ F : PlaneMap, ∃ r δ, 1<r ∧ P.card=3*r+1 ∧ Pair (P.image F) r 3 δ) :=
  low_shape hn he hx hm hv hf

theorem jamison_odd_four_congruence (hn : 5≤P.card) (he : OnEllipse P)
    (hodd : Odd P.card) (hx : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+4=2*P.card)
    (hv : vacancies P i≤4) (hf : ¬FitsOrder P (lines P).card) :
    vacancies P i=4 ∧ P.card%6=1 ∧ ExactOrder P (2*P.card-2) :=
  odd_close hn he hodd hx hm hv hf

end Directions
