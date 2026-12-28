module

public import Directions.Occupancy.HullEstimate

/-!
# A large conic at the extremal number of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {S : Finset ℂ} {n m : ℕ}

theorem narrow {a : ℕ} (hn : 2500 ≤ n) (hm : 2*m ≤ 3*n+6) (ha : a ≤ n-2)
    (hu : n/8 < a) (he : Second n m a) : 1600*n > 10000*(n-2-a) := by
  have hc : 10000*m ≤ 15012*n := by omega
  have hb : 10000*(2*m) ≤ 2*10000*n + 10000*n + 10000*6 := by omega
  have hd : 10000*(n-2-a) ≤ 8750*n := by omega
  by_contra! h
  by_cases h0 : 10000*(n-2-a) ≤ 1694*n
  · exact interval (L := 14) (E := 12) (F := 344) (u := 8294) (v := 12056)
        hn (by decide) ha hc hb he (J := 1600) (by omega) h0
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h1 : 10000*(n-2-a) ≤ 1940*n
  · exact interval (L := 13) (E := 12) (F := 324) (u := 8048) (v := 11698)
        hn (by decide) ha hc hb he (J := 1694) (by omega) h1
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h2 : 10000*(n-2-a) ≤ 2583*n
  · exact interval (L := 11) (E := 12) (F := 284) (u := 7405) (v := 11056)
        hn (by decide) ha hc hb he (J := 1940) (by omega) h2
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h3 : 10000*(n-2-a) ≤ 4135*n
  · exact interval (L := 9) (E := 12) (F := 244) (u := 5853) (v := 13003)
        hn (by decide) ha hc hb he (J := 2583) (by omega) h3
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h4 : 10000*(n-2-a) ≤ 6538*n
  · exact interval (L := 6) (E := 12) (F := 184) (u := 3450) (v := 14626)
        hn (by decide) ha hc hb he (J := 4135) (by omega) h4
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h5 : 10000*(n-2-a) ≤ 8129*n
  · exact interval (L := 4) (E := 12) (F := 144) (u := 1859) (v := 16008)
        hn (by decide) ha hc hb he (J := 6538) (by omega) h5
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h6 : 10000*(n-2-a) ≤ 8612*n
  · exact interval (L := 3) (E := 12) (F := 124) (u := 1376) (v := 14263)
        hn (by decide) ha hc hb he (J := 8129) (by omega) h6
        (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h7 : 10000*(n-2-a) ≤ 8727*n
  · exact interval (L := 3) (E := 12) (F := 124) (u := 1261) (v := 15712)
        hn (by decide) ha hc hb he (J := 8612) (by omega) h7
        (by decide) (by decide) (by decide) (by decide) (by decide)
  exact interval (L := 3) (E := 12) (F := 124) (u := 1238) (v := 16057)
      hn (by decide) ha hc hb he (J := 8727) (by omega) hd
      (by decide) (by decide) (by decide) (by decide) (by decide)

namespace Polygon

variable (a : Polygon S)

include a in
theorem core (hn : 2500 ≤ n) (hs : S.card = n-2) (hm : 2*(slopeSet S).card ≤ 3*n+6) :
    ∃ q : Coeff, q ≠ 0 ∧ n/8 < (locus S q).card := by
  by_contra! h
  have he := a.first (by omega) h 3
  have hw : norm2 3 = 20 := by have := norm2_formula 3;omega
  rw [hw,hs] at he
  have hq : 10000*((n-2-2)*(n/8)) ≤ 1250*n*n := by
    calc
      _ = (n-2-2)*(10000*(n/8)) := by ring
      _ ≤ n*(1250*n) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hh := estimate (D := 10000) (n := n) (u := 9988) (v := 19850)
    (M := 15012) (T := 10000) (R := 1250*n+20000)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [mul_add,add_mul]; omega) he
  omega

include a in
theorem conic (hn : 2500 ≤ n) (hs : S.card = n-2) (hm : 2*(slopeSet S).card ≤ 3*n+6) :
    ∃ A ⊆ S, OnConic A ∧ 21*n < 25*(A.card+2) := by
  obtain ⟨q,hq,hu⟩ := a.core hn hs hm
  have he : Second n (slopeSet S).card (locus S q).card := by
    intro L
    simpa only [hs] using (a.second q L)
  have ht := narrow hn hm (hs ▸ card_le_card (locus_subset S q)) hu he
  exact ⟨_,locus_subset S q,conic_locus hq,by omega⟩

end Polygon

end Corners

end Directions
