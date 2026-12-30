module

public import Lift30.Background.Supports.StrideSpectrum

/-!
# Exact least orders are eventually periodic, with explicit thresholds
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

def Order (n m N : ℕ) :=
  ∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N

theorem low_order (hn : 5≤n) (hm : m+4≤2*n) (hN : m+2<N) :
    Order n m N ↔ FitsLow n m 2 N := by
  constructor
  · intro ho
    rcases hm.eq_or_lt with he|he
    · have hf := (jamison_four_orders hn (N:=N)).mp
        (by rw [show 2*n-4=m by omega];exact ho)
      rcases hf with hh|⟨-,hv,⟨h,k,hk,hh,hl,hd⟩|ht⟩
      · omega
      · exact ⟨h,k,by omega,hk,hd,.inl ⟨by omega,by omega⟩⟩
      rcases ht with ⟨k,hk⟩|⟨h,k,hk,hh,hl,hd,hs,ho⟩
      · exact ⟨2,k,by omega,by omega,even_iff_two_dvd.mp hv,.inr
          ⟨he,by omega,by decide,.inl rfl⟩⟩
      have hk' : 2≤k := by
        by_contra! h
        have hx := hs (by omega)
        rw [show 2*k-1=1 by omega,one_mul] at hl
        omega
      exact ⟨h,k,Nat.pos_of_mul_pos_left (show 0<(2*k-1)*h by omega),hk',hd,
        .inr ⟨he,by omega,hh,.inr ho⟩⟩
    rcases (jamison_ellipse_orders hn (by omega : m+5≤2*n)).mp ho with
      ⟨hh,-⟩|⟨-,h,k,hk,he,hb,hd⟩
    · omega
    exact ⟨h,k,by omega,hk,hd,.inl ⟨he,hb⟩⟩
  intro h
  have hp : 0<N := by omega
  have hg := isPrimitiveRoot_exp N hp.ne'
  obtain ⟨P,-,-,hc,hl,hx⟩ := host_exact hn le_rfl hp hg
    ((low_iff hn le_rfl hm hN hg).mpr h)
  exact ⟨P,hc,hl,hx⟩

theorem low_period : FitsLow n m t (N+Nat.lcm m (m+2)) ↔ FitsLow n m t N := by
  have he (h k) (ha : (m=(2*k-1)*h ∧ 2*n≤m+h) ∨
      (m+4=2*n ∧ m+2=(2*k-1)*h ∧ Even h ∧ (h=2 ∨ ∃ d, 1<d ∧ Odd d ∧ d∣h))) :
      h∣Nat.lcm m (m+2) := by
    rcases ha with ⟨hm,-⟩|⟨-,hm,-⟩
    · exact dvd_trans (hm ▸ dvd_mul_left ..) (Nat.dvd_lcm_left ..)
    exact dvd_trans (hm ▸ dvd_mul_left ..) (Nat.dvd_lcm_right ..)
  constructor
  · rintro ⟨h,k,hh,hk,hd,ha⟩
    exact ⟨h,k,hh,hk,(Nat.dvd_add_left (he h k ha)).mp hd,ha⟩
  rintro ⟨h,k,hh,hk,hd,ha⟩
  exact ⟨h,k,hh,hk,(Nat.dvd_add_left (he h k ha)).mpr hd,ha⟩

theorem large_iff (hn : 5≤n) (hN : limit n 2≤N) :
    Order n m N ↔ Possible n m 2 N := by
  by_cases hm : m+4≤2*n
  · rw [low_order hn hm (by have := limit_lower n 2;omega),Possible]
    simp [hm,show ¬2*n≤m+3 by omega]
  rw [Possible]
  constructor
  · rintro ⟨P,hp,hl,-⟩
    exact .inr ⟨by omega,by simpa [←hp,←hl] using lines_le_choose P⟩
  rintro (⟨h,-⟩|⟨hl,hu⟩)
  · omega
  exact all_large hn hl (by simpa using hu) hN

theorem periodic (hn : 5≤n) (hN : limit n 2≤N) :
    Order n m (N+Nat.lcm m (m+2)) ↔ Order n m N := by
  rw [large_iff hn (by omega),large_iff hn hN,Possible,Possible,low_period]

end Turn.Run

end Directions
