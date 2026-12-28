module

public import Directions.NearMinimum.RateRowsFixed

/-!
# Exact spectrum of observed triple counts with a full number of rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews CompleteViews.Board CompleteViews.Rates
open scoped Classical

variable {n d K B : ℕ} {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri}

/-- The complete arithmetic test, including the fourfold exception. -/
theorem complete_triangle_record_spectrum (hd : 0<d) (hn : gapThreshold (d+1)<n)
    (hc : K+4≤(d+1)*n) :
    (∃ (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri),
      P.card=n ∧ General P ∧ (∀ i∈I, (T i).Proper P) ∧ Set.InjOn T ↑I ∧ I.card=d*n ∧
      (observations I T (available P T)).card=K) ↔
    (∃ m, n≤m ∧ K=d*m ∧ d≤(n.gcd m-1)*(n.gcd m-2)) ∨
      (d=1 ∧ 4∣n ∧ K+6=2*n) := by
  apply Iff.trans _ (count_iff hd hn hc)
  constructor
  · rintro ⟨P,I,T,hp,hg,ht,hi,hr,hk⟩
    exact ⟨P,hp,I,T,⟨hg,ht,hi⟩,hr,hk⟩
  rintro ⟨P,hp,I,T,cfg,hr,hk⟩
  exact ⟨P,I,T,hp,cfg.gen,cfg.proper,cfg.unique,hr,hk⟩

/-- With one row per point, a single extra count can escape the gcd test. -/
theorem one_row_per_point_spectrum (hn : gapThreshold 2<n) (hc : K+4≤2*n) :
    (∃ P : Finset ℂ, P.card=n ∧ exactCost P n K) ↔
      (n≤K ∧ 3≤n.gcd K) ∨ (4∣n ∧ K+6=2*n) := by
  have ht := count_iff (by decide : 0<1) hn hc
  rw [one_mul] at ht
  apply ht.trans
  simp only [window,choices,one_mul,true_and]
  constructor
  · rintro (⟨m,hl,rfl,hd⟩|he)
    · left
      refine ⟨hl,?_⟩
      by_contra! h
      rw [Nat.sub_eq_zero_of_le (show n.gcd K≤2 by omega),mul_zero] at hd
      omega
    exact Or.inr he
  rintro (⟨hl,hd⟩|he)
  · exact Or.inl ⟨K,hl,rfl,Nat.mul_pos (by omega) (by omega)⟩
  exact Or.inr he

theorem complete_triangle_direction_identity (hp : General P)
    (ht : ∀ i∈I, (T i).Proper P) (hi : Set.InjOn T ↑I) (hd : 0<d)
    (hn : gapThreshold (d+1)<P.card) (hr : I.card=d*P.card)
    (hc : (observations I T (available P T)).card+4≤(d+1)*P.card)
    (hs : 2≤d ∨ (observations I T (available P T)).card+13≤2*P.card) :
    (observations I T (available P T)).card=d*(lines P).card :=
  flat_price ⟨hp,ht,hi⟩ hd hn hr hc hs

theorem direction_identity_sharp {s : ℕ} (hs : 2≤s) :
    ∃ P : Finset ℂ, P.card=6*s ∧ (lines P).card+6=2*P.card ∧
      exactCost P P.card (2*P.card-12) := dozen hs

/-- First budget at which an optimizer need not be an affine regular polygon. -/
theorem complete_triangle_nonregular_iff (hd : 0<d) (hn : gapThreshold (d+1)<n)
    (hc : B+4≤(d+1)*n) :
    (∃ P : Finset ℂ, P.card=n ∧ realizes P (d*n) B ∧ ¬regularPolygon P) ↔
      ∃ g, 3≤g ∧ g∣n ∧ d≤(g-1)*(g-2) ∧ d*(n+g)≤B := by
  constructor
  · rintro ⟨P,rfl,⟨I,T,cfg,hr,hk⟩,hne⟩
    have he : exactCost P (d*P.card) (data P I T).card := ⟨I,T,cfg,hr,rfl⟩
    have hc' := (Nat.add_le_add_right hk 4).trans hc
    have hp := mt (flat_polygon hd hn hc' he).mpr hne
    rcases flat_arithmetic hd hn hc' he with ⟨m,g,hl,hK,hg,h₁,h₂,h₃⟩|⟨rfl,hd',hh⟩
    · have ht : P.card<m := by
        by_contra! h
        exact hp (hK.le.trans (Nat.mul_le_mul_left _ h))
      have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) (Nat.dvd_sub h₂ h₁)
      exact ⟨g,hg,h₁,h₃,(Nat.mul_le_mul_left d (by omega : P.card+g≤m)).trans (hK.ge.trans hk)⟩
    have := (max_lt_iff.mp hn).2
    exact ⟨4,by decide,hd',by decide,by omega⟩
  rintro ⟨g,hg,hg',hs,hb⟩
  have he : regularCost n d (d*(n+g)) :=
    ⟨n+g,g,Nat.le_add_right _ _,rfl,hg,hg',dvd_add hg' (dvd_refl g),hs⟩
  have hc' := (Nat.add_le_add_right hb 4).trans hc
  have hp : 0<n := by have := (max_lt_iff.mp hn).2;omega
  obtain ⟨P,rfl,ht⟩ := (count_iff hd hn hc').mpr (Or.inl ((normal_gcd hp hd).mp he))
  refine ⟨P,rfl,?_,fun h => ?_⟩
  · obtain ⟨I,T,cfg,hr,hk⟩ := ht
    exact ⟨I,T,cfg,hr,hk.le.trans hb⟩
  exact (Nat.mul_lt_mul_of_pos_left (by omega : P.card<P.card+g) hd).not_ge
    ((flat_polygon hd hn hc' ht).mp h)

end Directions
