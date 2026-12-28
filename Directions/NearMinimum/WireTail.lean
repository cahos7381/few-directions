module

public import Directions.NearMinimum.WireMedium

/-!
# Summing large conic contributions over all scales
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {α β C T D L : ℕ}

def pairs (P : Finset ℂ) (T : ℕ) := ∑ X∈family P T, X.card^2

theorem separate_levels (P : Finset ℂ) (T : ℕ) :
    pairs P T ≤ 4*T^2*(family P T).card + pairs P (2*T) := by
  have hh (X) (_ : X∈family P T) :
      X.card^2≤4*T^2+if 2*T≤X.card then X.card^2 else 0 := by
    split
    · exact Nat.le_add_left ..
    next he => have := Nat.pow_le_pow_left (le_of_not_ge he) 2;nlinarith
  apply (sum_le_sum hh).trans_eq
  have he : (family P T).filter (fun X => 2*T≤X.card) = family P (2*T) := by
    ext X
    simp only [mem_filter,in_family]
    exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩,fun ⟨h,h'⟩ => ⟨⟨h,by omega⟩,h'⟩⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,←sum_filter,he,pairs]

theorem tail (hP : Regular P) (hI : Rich.Input s α β C)
    (h : Adequate s α β C P.card r) (hm : modest P) (ht : r≤T) :
    16*T*pairs P T ≤ 12*T*P.card^2 + r*P.card^2 := by
  suffices ∀ i T : ℕ, P.card+1≤T+i → r≤T →
      16*T*pairs P T ≤ 12*T*P.card^2 + r*P.card^2 from
    this (P.card+1) T (by omega) ht
  intro i
  induction i with
  | zero =>
    intro T ht _
    have he : family P T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hf,hh⟩ := in_family.mp hx
      have := card_le_card hf.sub
      omega
    simp [pairs,he]
  | succ i ih =>
    intro T hT ht
    by_cases ha : 36*P.card≤T^2
    · have he : 4*pairs P T≤3*P.card^2 := large_squares hP.gen ha hm
      linarith only [Nat.mul_le_mul_left T he,Nat.zero_le (r*P.card^2)]
    have hp := h.positive hI
    have hh := ih (2*T) (by omega) (by omega)
    have hb := medium hP hI h ht (by omega)
    have hc := Nat.mul_le_mul_left (32*T) (separate_levels P T)
    linarith only [hh,hb,hc]

theorem force_major (hP : Regular P) (hd : (slopeSet P).card≤P.card+k)
    (hn : 0<P.card) (hI : Rich.Input s α β C)
    (h : Adequate s α β C P.card r) (hl : 1000*r*(k+10)≤P.card) :
    ∃ X, Full P X ∧ 2*P.card<3*X.card := by
  by_contra! h₀
  have hm : modest P := h₀
  have hp := h.positive hI
  have ht := tail hP hI h hm (T:=r) le_rfl
  have hh : 16*pairs P r≤13*P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [ht]
  have hr : r≤P.card := by nlinarith
  have he := coverage hP hd hp hr
  have hs : (covered P r).card≤pairs P r := cover_square P r
  have hl' := Nat.mul_le_mul_right P.card hl
  linarith only [he,hs,hl',hh,pow_pos hn 2]

end Wiring

end Directions
