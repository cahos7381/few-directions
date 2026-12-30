module

public import Lift30.Background.Results.JamisonCloseEqual

/-!
# The sharp same-order bound for an actual adjacent pair at equality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Threshold

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals


theorem polygon_upper (hP : Regular P) (hn : 5≤P.card)
    (hf : FitsOrder P (lines P).card) (hi : i+1<(lines P).card) :
    vacancies P i+2*P.card≤2*(lines P).card+2 := by
  obtain ⟨Q,hQ,hs,hc,he,ht⟩ := full_extension hP hn rfl hf
  have hv := exact_pair hQ he (i:=i) (by rwa [hc])
  rw [retained hP hQ hs ht hv]
  have hl := ends_upper ((image_mono (slot Q i) hs).trans_eq (slot_range hQ i))
  rw [card_image_of_injOn ((slot_inj hQ i).mono (coe_subset.mpr hs))] at hl
  omega

theorem polygon_equal (hn : 5≤n) (hu : m+j=2*n) (hj : 4≤j) (he : Even j)
    (hl : 2*j≤m+2) : Realized n m j m := by
  obtain ⟨k,hk⟩ := he
  rw [show j=2*(k-1+1) by omega]
  exact realized_polygon hn (by omega) (by omega) (by omega)

def high (n m j N : ℕ) := Even j ∧
    ((N=m ∧ 2*j≤m+2) ∨ (m<N ∧ 2*j≤n ∧ j∣n ∧ j∣N))

theorem high_needed (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) (hu : (lines P).card+vacancies P i=2*P.card)
    (hj : 6≤vacancies P i) (ho : ExactOrder P N) :
    high P.card (lines P).card (vacancies P i) N := by
  have he := ho.fits.ellipse ho.1
  have hp : Regular P := ⟨he.general,hx⟩
  refine ⟨even_vacancies hp i,?_⟩
  rcases (ho.fits.count ho.1).eq_or_lt with h|h
  · have := polygon_upper hp hn (by rw [h];exact ho.fits) hi
    exact .inl ⟨h.symm,by omega⟩
  have hf : ¬FitsOrder P (lines P).card := fun ha => h.not_ge (ho.min (by omega) ha)
  obtain ⟨-,k,hk,hc,F,g,hg,-,hF⟩ := Petals.equality hn he hx (by omega) hf hi hu
  refine .inr ⟨h,?_,⟨k,by rw [hc,mul_comm]⟩,?_⟩
  · exact (Nat.mul_le_mul_right _ hk).trans hc.ge
  exact ((layers_order hn (by omega) hk hg hF ho.1).mp ho.fits).1

theorem high_build (hn : 5≤n) (hu : m+j=2*n) (hj : 6≤j) (ha : high n m j N) :
    Realized n m j N := by
  rcases ha with ⟨he,⟨rfl,ht⟩|⟨hN,hk,⟨k,hc⟩,hd⟩⟩
  · exact polygon_equal hn hu (by omega) he ht
  have hh : 2≤k := by
    by_contra! h
    have := Nat.mul_le_mul_left j (show k≤1 by omega)
    omega
  exact from_equal hn (by omega) hu he hh (by rw [hc,mul_comm]) hN hd

end Turn.Threshold

end Directions
