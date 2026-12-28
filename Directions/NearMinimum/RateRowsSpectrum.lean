module

public import Directions.NearMinimum.RateRowsException

/-!
# Arithmetic spectrum of exact record counts on the constant interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

def window (n d K : ℕ) :=
  (∃ m, n≤m ∧ K=d*m ∧ d≤choices (n.gcd m)) ∨ (d=1 ∧ 4∣n ∧ K+6=2*n)

theorem normal_gcd (hn : 0<n) (hd : 0<d) :
    regularCost n d K ↔ ∃ m, n≤m ∧ K=d*m ∧ d≤choices (n.gcd m) := by
  constructor
  · rintro ⟨m,g,hl,hk,hg,h₁,h₂,h₃⟩
    have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m hn) (Nat.dvd_gcd h₁ h₂)
    exact ⟨m,hl,hk,h₃.trans (Nat.mul_le_mul (Nat.sub_le_sub_right hh _) (Nat.sub_le_sub_right hh _))⟩
  rintro ⟨m,hl,hk,hg⟩
  have h : 3≤n.gcd m := by
    by_contra! h'
    simp only [choices,Nat.sub_eq_zero_of_le (show n.gcd m≤2 by omega),mul_zero] at hg
    omega
  exact ⟨m,_,hl,hk,h,Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..,hg⟩

theorem count_iff (hd : 0<d) (hn : gapThreshold (d+1)<n) (hc : K+4≤(d+1)*n) :
    (∃ P : Finset ℂ, P.card=n ∧ exactCost P (d*n) K) ↔ window n d K := by
  have hl : 49≤n := by have := (max_lt_iff.mp hn).2;omega
  unfold window
  rw [←normal_gcd (by omega) hd]
  constructor
  · rintro ⟨P,rfl,he⟩
    exact flat_arithmetic hd hn hc he
  intro h
  obtain ⟨X,hx,hu,ht⟩ : ∃ X : Finset ℂˣ, X.card=n ∧ (∀ x∈coords X, ‖x‖=1) ∧ Table X d K :=
    h.elim (realize_normal hd hl hc) (realize_exception hl)
  have hh := table_recorded (card_pos.mp (show 0<X.card by omega)) hu ht
  rw [hx] at hh
  exact ⟨_,(card_coords X).trans hx,hh⟩

end CompleteViews.Rates

end Directions
