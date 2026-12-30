module

public import Addenda.Configurations.OddSpanWitness

/-!
# From one adjacent pair to the first pair, and the interior spectrum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem Piece.first (o : Piece w q e N) :
    Realized (2*q+1) (4*q+2*e) 2 N := by
  obtain ⟨F,hx,hv⟩ := o.cert.realize o.circle
  have he := exact_image o.order F
  exact ⟨_,by rw [card_image_of_injective _ F.injective,o.size],
    he.fits.ellipse he.1,hx,by rw [card_lines_affine,card_lines,←prod_card,o.count],hv,he⟩

theorem interior (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    Realized (2*q+1) (4*q+2*e) 2 N ↔ Odd N ∨ validOrder (q+e) N := by
  constructor
  · intro h
    rcases Nat.even_or_odd N with he|he
    · exact .inr (interior_need h hq ht hN he)
    exact .inl he
  intro h
  obtain ⟨i,hi⟩ := interior_get hq hN h
  exact Piece.first ⟨hq,ht,hN,step_of_key (by omega) hi⟩

theorem interior_n (hn : 5≤n) (ho : Odd n) (he : Even m) (hl : 2*n≤m+2)
    (hu : m+7<3*n) (hN : m<N) :
    Realized n m 2 N ↔
      Odd N ∨ (2*(m-n+1)<N ∧ (N%4≠2 ∨ 4*(m-n+2)<N)) := by
  obtain ⟨q,rfl⟩ := ho
  obtain ⟨a,ha⟩ := he
  have h : m=4*q+2*(a-2*q) := by omega
  rw [h,interior (by omega) (by omega) (by omega),validOrder]
  exact or_congr Iff.rfl (and_congr (by omega) (or_congr Iff.rfl (by omega)))

theorem first_of_pair (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn re ↑P)
    (hv : vacancies P i=2) (ho : ExactOrder P N) :
    Realized P.card (lines P).card 2 N := by
  obtain ⟨M,F,o⟩ := rail ⟨he.general,hx⟩ he hn hv
  have hs : Attained (P.image F) 2 := ⟨P,F,i,rfl,hx,hv⟩
  obtain ⟨L,hy,ha⟩ :=
    (hs.extract o.image_unit (by rw [card_image_of_injective _ F.injective];omega)).realize o.image_unit
  have ht := exact_image (exact_image ho F) L
  exact ⟨_,by rw [card_image_of_injective _ L.injective,card_image_of_injective _ F.injective],
    ht.fits.ellipse ht.1,hy,by rw [card_lines_affine,card_lines_affine],ha,ht⟩

def allowed (n m N : ℕ) :=
  n≤m ∧ m≤N ∧ m+7≤3*n ∧
    ((N=m ∧ m+7<3*n) ∨
     (m<N ∧ 2*n≤m+2 ∧
       (m+7=3*n ∨ (2*(m-n+1)<N ∧ (N%4≠2 ∨ 4*(m-n+2)<N)))))

theorem odd_test (hn : 5≤n) (ho : Odd n) (hm : Even m) (he : Even N) :
    Realized n m 2 N ↔ allowed n m N := by
  have hu := Nat.not_odd_iff_even.mpr he
  have hx := Nat.not_even_iff_odd.mpr ho
  have hv := Nat.even_iff.mp hm
  have hy := Nat.odd_iff.mp ho
  constructor
  · intro h
    have hb : basic n m N := by
      obtain ⟨P,rfl,-,h',rfl,hv',ho'⟩ := h
      exact basic_needed hn h' hv' ho'
    obtain ⟨hl,hN,ht,hh,-⟩ := hb
    refine ⟨hl,hN,ht,?_⟩
    rcases ht.eq_or_lt with ht|ht
    · have hh' := (top_iff hn ho ht).mp h
      exact .inr ⟨hh',by omega,.inl ht⟩
    rcases hN.eq_or_lt with hN|hN
    · exact .inl ⟨hN.symm,ht⟩
    have ha : 2*n≤m+2 := by
      rcases hh with h'|h'|⟨_,h'⟩
      · omega
      · omega
      exact (hx h').elim
    exact .inr ⟨hN,ha,.inr (((interior_n hn ho hm ha ht hN).mp h).resolve_left hu)⟩
  rintro ⟨hl,hN,ht,⟨hr,h'⟩|⟨ha,hb,hc⟩⟩
  · subst N
    by_cases hh : 2*n≤m+3
    · exact fill_build hn hh (by omega)
    exact (jamison_neighbors_first hn (by omega)).mpr
      ⟨hl,⟨1,rfl⟩,le_rfl,.inl ⟨rfl,by omega⟩⟩
  rcases ht.eq_or_lt with ht|ht
  · exact top_build hn ho ht ha
  exact (interior_n hn ho hm hb ht ha).mpr (.inr (hc.resolve_left ht.ne))

end Turn.Span

end Directions
