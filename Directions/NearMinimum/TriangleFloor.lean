module

public import Directions.NearMinimum.LowRowsValues

/-!
# Exact record budgets from zero up to a fixed multiple of the point count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open CompleteViews
open scoped Classical
variable {n K r s : ℕ}

/-- Row counts and record budgets are ordered in opposite directions. -/
theorem feasibleRows_mono (h : r∈feasibleRows n K) (hs : s≤r) {B : ℕ} (hb : K≤B) :
    s∈feasibleRows n B := by
  obtain ⟨P,I,T,hp,cfg,hi,hc⟩ := h
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq (show s≤I.card by omega)
  refine ⟨P,J,T,hp,cfg.restrict hj,hj',?_⟩
  change (data P I T).card ≤ K at hc
  change (data P J T).card ≤ B
  rw [size] at hc ⊢
  apply le_trans _ (hc.trans hb)
  apply card_le_card
  apply image_mono
  intro e he
  exact at_row.mpr ⟨hj (at_row.mp he).1,(at_row.mp he).2⟩

theorem feasibleRows_interval (h : IsGreatest (feasibleRows n K) r) :
    s∈feasibleRows n K ↔ s≤r := ⟨fun he => h.2 he,fun he => feasibleRows_mono h.1 he le_rfl⟩

/-- Maximum row count when the budget is smaller than n. -/
def triangleLow (n K : ℕ) :=
  if K+3<n then 0
  else if K+3=n then (if 3∣n then 6 else 2)
  else if K+2=n then (if n%3=1 then (if Even n then 4 else 3) else 6)
  else 6

theorem complete_triangle_low (hn : 10≤n) (hk : K<n) :
    IsGreatest (feasibleRows n K) (triangleLow n K) := by
  unfold triangleLow
  split
  next he => exact Floor.no_values (by omega) he
  split
  next he => exact Floor.first_price hn he
  split
  next he => exact Floor.second_price hn he
  exact Floor.third_price hn (by omega)

/-- First possible record count at a prescribed positive row count up to n. -/
def triangleMinimum (n r : ℕ) :=
  if r=0 then 0
  else if r≤(if 3∣n then 6 else 2) then n-3
  else if r≤(if n%3=1 then (if Even n then 4 else 3) else 6) then n-2
  else if r≤6 then n-1 else n

theorem complete_triangle_minimum (hn : 10≤n) (hr : r≤n) :
    r∈feasibleRows n K ↔ triangleMinimum n r ≤ K := by
  by_cases hk : K<n
  · rw [feasibleRows_interval (complete_triangle_low hn hk)]
    unfold triangleLow triangleMinimum
    split_ifs <;> omega
  have h : n∈feasibleRows n n := by
    obtain ⟨I,T,cfg,hi,hc⟩ := OrbitTable.attain (by omega : 7≤n) (by omega : 1+2≤n)
    rw [one_mul] at hi hc
    exact ⟨_,I,T,card_roots (by omega),cfg,hi,hc.le⟩
  exact iff_of_true (feasibleRows_mono h hr (by omega)) (by
    unfold triangleMinimum
    split_ifs <;> omega)

theorem seven_rows (hn : 10≤n) (hr : 7≤r) (h : r∈feasibleRows n K) : n≤K := by
  by_contra! hk
  have := Floor.six h (by omega) hk
  omega

/-- The two exact ranges joined at one record per point. -/
def rowCapacity (n K : ℕ) := if K<n then triangleLow n K else triangleMax n K

theorem complete_triangle_all_linear (D : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ K, K≤D*n →
      IsGreatest (feasibleRows n K) (rowCapacity n K) := by
  obtain ⟨N,hN⟩ := complete_triangle_linear D
  refine ⟨max 10 N,?_⟩
  intro n hn K hk
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  unfold rowCapacity
  split
  next he => exact complete_triangle_low h₁ he
  exact hN n h₂ K (by omega) hk

theorem complete_triangle_decision (D : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ K, K≤D*n → ∀ r, r∈feasibleRows n K ↔ r≤rowCapacity n K := by
  obtain ⟨N,hN⟩ := complete_triangle_all_linear D
  exact ⟨N,fun n hn K hk _ => feasibleRows_interval (hN n hn K hk)⟩

end Directions
