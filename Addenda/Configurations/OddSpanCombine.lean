module

public import Addenda.Configurations.OddSpanApply

/-!
# One criterion for all orders at two vacant incidences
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

def spectrum (n m N : ℕ) :=
  if Even n then
    n≤m ∧ m≤N ∧ m+7≤3*n ∧ (m=N ∨ 2*n≤m+4) ∧ (Even m → Even N)
  else if Odd N ∨ Odd m then
    n≤m ∧ m≤N ∧ m+7≤3*n ∧ (m=N ∨ 2*n≤m+3)
  else allowed n m N

theorem spectrum_first (hn : 5≤n) : Realized n m 2 N ↔ spectrum n m N := by
  unfold spectrum
  split_ifs with h h'
  · exact jamison_even_pair_first hn h
  · have hp := Nat.not_even_iff_odd.mp h
    rcases h' with hN|hm
    · exact jamison_odd_host_first hn hp hN
    constructor
    · rintro ⟨P,rfl,_,hx,rfl,hv,ho⟩
      obtain ⟨hl,hN,hu,hh,-⟩ := basic_needed hn hx hv ho
      exact ⟨hl,hN,hu,by tauto⟩
    rintro ⟨hl,hN,hu,hh⟩
    rcases hh with hh|hh
    · subst N
      by_cases ht : 2*n≤m+3
      · exact (jamison_two_holes_odd hn ht hm).mpr ⟨le_rfl,hu⟩
      exact (jamison_neighbors_first hn (by omega)).mpr
        ⟨hl,⟨1,rfl⟩,le_rfl,.inl ⟨rfl,by omega⟩⟩
    exact (jamison_two_holes_odd hn hh hm).mpr ⟨hN,hu⟩
  push Not at h'
  exact odd_test hn (Nat.not_even_iff_odd.mp h) h'.2 h'.1

def trimCase (P : Finset ℂ) (q e N : ℕ) :=
  P.card=2*q+1 ∧ (lines P).card=4*q+2*e ∧ ExactOrder P N ∧ Attained P 2

theorem trim_shape (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    trimCase P q e N ↔ ∃ (F : PlaneMap) (w : ℂ),
      P.image F=trim w q e ∧ admissibleStep w (q+e) N := by
  constructor
  · rintro ⟨hp,hm,ho,hv⟩
    obtain ⟨F,i,hx,hv⟩ := Rim.presentation.mp hv
    have ha := exact_image ho F
    have he := ha.fits.ellipse ha.1
    have hc := card_image_of_injective P F.injective
    obtain ⟨L,g,c,o⟩ := extract_duo ⟨he.general,hx⟩ he (by omega) hv
    rw [show ((P.image F).card+1)/2=q+1 by omega,show (P.image F).card/2=q by omega] at o
    have h : Mark ((P.image F).image L) g c q (4*q+2*e) N :=
      ⟨o,by rw [prod_card,card_codes_affine,card_codes_affine,←card_lines,hm],
        exact_image ha L,Nat.even_iff.mpr (by omega),.inl hN⟩
    obtain ⟨-,G,w,hw,hg⟩ := trim_form h (e:=e) rfl (by omega)
    exact ⟨(F.trans L).trans G,w,by rw [image_image,image_image] at hw;exact hw,hg⟩
  rintro ⟨F,w,hF,hw⟩
  have o : Piece w q e N := ⟨hq,ht,hN,hw⟩
  have hc := o.size
  have hm := o.count
  have he := exact_image o.order F.symm
  rw [←hF,card_image_of_injective _ F.injective] at hc
  rw [←hF,prod_card,card_codes_affine,←card_lines] at hm
  rw [←hF,image_affine_symm] at he
  obtain ⟨G,hg,hh⟩ := o.cert.realize o.circle
  rw [←hF,image_image] at hg hh
  exact ⟨hc,hm,he,Rim.presentation.mpr ⟨F.trans G,0,hg,hh⟩⟩

end Turn.Span

end Directions
