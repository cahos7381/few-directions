module

public import Lift30.Background.Rigidity.CloseDepthBudget

/-!
# Projections of configurations with four or fewer vacancies
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin


theorem normalize_four (hn : 5≤P.card) (hm : (lines P).card+4=2*P.card)
    (ho : FitsOrder P (2*P.card-2)) :
    ∃ F : PlaneMap, ∃ r d δ, 2*P.card-2=2*r*d ∧ Pair (P.image F) r d δ := by
  obtain ⟨L,hL⟩ := ho
  have he : Border (P.image L) (2*P.card-2) := ⟨by omega,hL,
    by rw [card_image_of_injective _ L.injective];omega,by rw [card_lines_affine];omega⟩
  obtain ⟨x,hx,r,d,δ,hN,h⟩ := he.obtain
  rw [shift_rotate (inv_ne_zero (unit_ne (he.unit _ hx))),image_image] at h
  exact ⟨L.trans (Symmetry.rotation x⁻¹),r,d,δ,hN,h⟩

theorem Pair.single_central (f : Pair (P.image F) 1 d δ) :
    Even P.card ∧ Critical.Central P := by
  have hn := f.size_exact
  rw [card_image_of_injective _ F.injective,one_mul] at hn
  refine ⟨?_,Critical.central_image (F:=F) rfl ?_⟩
  · obtain ⟨t,ht⟩ := f.odd
    exact ⟨t+1,by omega⟩
  intro x hx
  apply f.closed_core _ hx
  have hv := (mem_roots f.hp).mp (f.sub hx)
  rw [←pow_mul,mul_comm d]
  simpa using hv

theorem low_shape (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hm : (lines P).card+4=2*P.card)
    (hv : vacancies P i≤4) (hf : ¬FitsOrder P (lines P).card) :
    (Even P.card ∧ Critical.Central P) ∨
      (vacancies P i=4 ∧ ExactOrder P (2*P.card-2) ∧
        ∃ F : PlaneMap, ∃ r δ, 1<r ∧ P.card=3*r+1 ∧ Pair (P.image F) r 3 δ) := by
  rcases Critical.central_or_close hn he hx hm hv hf with h|h
  · exact .inl h
  obtain ⟨F,r,d,δ,-,f⟩ := normalize_four hn hm h.fits
  by_cases hr : r=1
  · subst r;exact .inl f.single_central
  have hp : 1<r := by have := f.width;omega
  obtain ⟨rfl,hv'⟩ := f.three hp ⟨P,F,i,rfl,hx,rfl⟩ hv
  have ht := f.size_exact
  rw [card_image_of_injective _ F.injective] at ht
  exact .inr ⟨hv',h,F,r,δ,hp,by omega,f⟩

theorem odd_close (hn : 5≤P.card) (he : OnEllipse P) (hodd : Odd P.card)
    (hx : Set.InjOn Complex.re ↑P) (hm : (lines P).card+4=2*P.card)
    (hv : vacancies P i≤4) (hf : ¬FitsOrder P (lines P).card) :
    vacancies P i=4 ∧ P.card%6=1 ∧ ExactOrder P (2*P.card-2) := by
  rcases low_shape hn he hx hm hv hf with ⟨h,-⟩|⟨h,ho,F,r,δ,_,hr,_⟩
  · exact (Nat.not_even_iff_odd.mpr hodd h).elim
  obtain ⟨a,ha⟩ := hodd
  exact ⟨h,by omega,ho⟩

end Turn.Rim

end Directions
