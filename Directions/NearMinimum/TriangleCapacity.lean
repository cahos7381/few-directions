module

public import Directions.NearMinimum.CentralRowsAttain

/-!
# Complete coverage by a conic and the exact capacity of the record budget
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {k d D n : ℕ}

/-- At the boundary of the integer budget even one exception is impossible.
For D=1 a separate linear lower bound on the row count is used. -/
theorem complete_triangle_conic (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hD : 0<D) (hd : 0<d)
    (ha : P.card ≤ d*I.card) (hr : (D-1)*P.card ≤ I.card)
    (hc : (observations I T (available P T)).card ≤ D*P.card)
    (hn : closureBound d D < P.card) : OnConic P :=
  (show Config P I T from ⟨hp,ht,hi⟩).all_conic hD hd ha hr hc hn

theorem complete_triangle_conic_many (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hD : 2≤D) (hr : (D-1)*P.card ≤ I.card)
    (hc : (observations I T (available P T)).card ≤ D*P.card)
    (hn : closureBound 1 D < P.card) : OnConic P :=
  complete_triangle_conic hp ht hi (by omega : 0<D) (by decide : 0<1)
    (by rw [one_mul];exact (Nat.le_mul_of_pos_left _ (by omega : 0<D-1)).trans hr) hr hc hn

/-- Already at the endpoint of one row per point there are no exceptions. -/
theorem full_rows_conic (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hr : P.card ≤ I.card)
    (hc : (observations I T (available P T)).card ≤ 2*P.card)
    (hn : closureBound 1 2 < P.card) : OnConic P :=
  complete_triangle_conic_many hp ht hi (by decide : 2≤2) (by simpa using hr) hc hn

/-- All possible row counts with a budget of K distinct records. -/
def feasibleRows (n K : ℕ) : Set ℕ :=
  {r | ∃ P I T, P.card=n ∧ Config P I T ∧ I.card=r ∧
    (observations I T (available P T)).card ≤ K}

theorem complete_triangle_capacity (hD : 0<D) :
    ∃ N, ∀ n ≥ N, IsGreatest (feasibleRows n (D*n)) (D*n) := by
  refine ⟨max 7 (capacityLimit D+1),?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have hl := (le_max_right ..).trans (show capacityLimit D ≤ n-1 by omega)
  constructor
  · obtain ⟨I,T,cfg,hi,hc⟩ := OrbitTable.attain h₁ (by omega : D+2≤n)
    exact ⟨_,I,T,card_roots (by omega),cfg,hi,hc.le⟩
  rintro r ⟨P,I,T,hp,cfg,hi,hc⟩
  subst n r
  exact cfg.capacity hD h₂ hc

/-- The rational-density interval where zero is the exact maximum. -/
theorem zero_exceptions_maximum (hD : 0<D) (hk : 0<k) (hd : 0<d)
    (hl : d*(D-1) ≤ k) (hu : k ≤ d*D) :
    ∃ N, ∀ n ≥ N, IsGreatest (feasibleExceptions n k d D) 0 := by
  refine ⟨max (closureBound d D+1) (max 7 (D+2)),?_⟩
  intro n hn
  obtain ⟨hn,hs⟩ := max_le_iff.mp hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hs
  constructor
  · obtain ⟨I,T,cfg,hi,hc⟩ := OrbitTable.attain h₁ h₂
    have he : (Directions.roots n).card=n := card_roots (by omega)
    refine ⟨_,I,T,he,cfg,?_,hc.le,?_⟩
    · rw [hi,←mul_assoc]
      exact Nat.mul_le_mul_right n hu
    exact fun _ hy _ => (card_le_card hy).trans_eq he
  rintro e ⟨P,I,T,hp,cfg,hr,hc,hm⟩
  subst n
  have hr' : (D-1)*P.card ≤ I.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ hl).trans hr
  have ho := cfg.all_conic hD hd ((Nat.le_mul_of_pos_left _ hk).trans hr) hr' hc hn
  have := hm P (Subset.refl _) ho
  omega

end Directions
