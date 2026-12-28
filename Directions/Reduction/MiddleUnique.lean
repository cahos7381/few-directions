module

public import Directions.Reduction.MiddleAffine

/-!
# Uniqueness of a balanced center
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem Balanced.equal (ha : Balanced P a) (hp : sep P) (i : ℕ) :
    (right P a i).card = (left P a i).card := by
  by_cases he : ∃ x, Edge P i a x
  · obtain ⟨x,hx⟩ := he
    exact (pair_balance hp hx).mp (ha.2 x hx.snd hx.ne.symm)
  have h₁ : right P a i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hu,ht⟩ := mem_filter.mp hx
    exact he ⟨x,ha.1,hx,ne_of_apply_ne Complex.re hu.ne,ht⟩
  have h₂ : left P a i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hu,ht⟩ := mem_filter.mp hx
    exact he ⟨x,ha.1,hx,ne_of_apply_ne Complex.re hu.ne',ht⟩
  rw [h₁,h₂]

theorem Balanced.stays (ha : Balanced P a) (hp : sep P) (i : ℕ) :
    slot P i a = slot P 0 a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := ha.equal hp i
    rw [←enter,←leave] at he
    have h₁ := card_sdiff_add_card_inter (Wiring.lower P (i+1) a) (Wiring.lower P i a)
    have h₂ := card_sdiff_add_card_inter (Wiring.lower P i a) (Wiring.lower P (i+1) a)
    rw [inter_comm] at h₂
    unfold slot at *
    omega

theorem Balanced.half (ha : Balanced P a) (hp : sep P) : 2*slot P 0 a + 1 = P.card := by
  have he := ha.stays hp (slopeSet P).card
  rw [hp.reverse ha.1,mirror] at he
  have := (hp.board 0).bound a ha.1
  omega

theorem Balanced.unique (ha : Balanced P a) (hb : Balanced P b) : a=b := by
  obtain ⟨F,hF⟩ := shear_separates P
  have hs : sep (P.image F) := hF
  have hu := (affine_balance F ha.1).mpr ha
  have hv := (affine_balance F hb.1).mpr hb
  have h₁ := hu.half hs
  have h₂ := hv.half hs
  exact F.injective ((hs.board 0).inj hu.1 hv.1 (by omega))

end Median

end Directions
