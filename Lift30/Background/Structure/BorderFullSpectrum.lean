module

public import Lift30.Background.Structure.BorderFullFlip

/-!
# The entire two-vacancy order spectrum, including n equal to five
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def twoBlocks (n r : ℕ) := block (base (2*n-2)) ((n+1)/2) (n/2) r

theorem small_gap (hn : 5≤P.card) (hP : Regular P)
    (hm : (lines P).card=2*P.card-2) (hv : vacancies P i=2)
    (hf : FitsOrder P (2*P.card-2)) :
    ∃ r, 1≤r ∧ r+2≤P.card/2 ∧ affineClass P=affineClass (twoBlocks P.card r) := by
  let N := 2*P.card-2
  let p := (P.card+1)/2
  let q := P.card/2
  have hn' : 3≤N := by unfold N;omega
  have hl : p+q=P.card := by unfold p q;omega
  obtain ⟨F,g,r,hg,hs,ha⟩ := extract_block hP hn hm hn' hv hf
  have he : IsPrimitiveRoot g N := by
    rcases hg with rfl|rfl
    · exact base_prim (by omega)
    exact (base_prim (by omega)).inv
  have o : Layout g p q r N := ⟨by unfold p;omega,by unfold q;omega,by unfold p q;omega,
    by unfold p q;omega,by omega,he⟩
  have ht : products (block g p q r)=roots N := by
    apply eq_of_subset_of_card_le (Rim.product_in o.positive o.root)
    rw [←ha,prod_card,card_codes_affine,←card_lines,hm,card_roots o.positive]
  have h' : N+2=2*(p+q) := by unfold N;omega
  obtain ⟨k,hk,hk',hc⟩ := normalize_gap hn' o.long h' ((o.cover h').mp ht) hg
  exact ⟨k,hk,hk',(affineClass_eq_iff.mpr ⟨F,ha⟩).trans hc⟩

def allowedOrder (n N : ℕ) :=
  (n=5 ∧ 9≤N) ∨
    (6≤n ∧ (N=2*n-2 ∨ (2*n-2<N ∧
      ((Even n ∧ Even N) ∨ (Odd n ∧ (N%4≠2 ∨ 4*n<N))))))

theorem order_needed (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card=2*P.card-2) (hv : vacancies P i=2)
    (he : ExactOrder P N) : allowedOrder P.card N := by
  have hl := he.fits.count he.1
  by_cases h : N=2*P.card-2
  · have ho := he.fits.ellipse he.1
    obtain ⟨r,hr,hr',-⟩ := small_gap hn ⟨ho.general,hx⟩ hm hv (by rw [←h];exact he.fits)
    exact .inr ⟨by omega,.inl h⟩
  by_cases hh : P.card=5
  · exact .inl ⟨hh,by omega⟩
  exact .inr ⟨by omega,.inr ⟨by omega,
    (jamison_path_spectrum (by omega : 6≤P.card) (by omega : 2*P.card-2<N)).mp
      ⟨_,i,rfl,hx,hm,hv,he⟩⟩⟩

theorem order_witness (h : allowedOrder n N) : Realized n (2*n-2) 2 N := by
  rcases h with ⟨rfl,hh⟩|⟨hn,rfl|⟨hN,he⟩⟩
  · exact five_realized hh
  · exact same_realized hn
  exact (jamison_path_realization hn hN).mpr he

end Turn.Margin

end Directions
