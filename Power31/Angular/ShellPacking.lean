/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.BandTransport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {T : Table} {g : ℕ → ℝ} {a n J : ℕ} {r K θ α : ℝ} {L U : ℕ → ℝ}

theorem shares_le_one (a n J : ℕ) (g : ℕ → ℝ)
    (h : ∀ i j : ℕ, i < j → j < J → U i < L j) :
    ∑ j ∈ range J, share a n g (L j) (U j) ≤ 1 := by
  let S := fun j => (bar a n).filter (band g (L j) (U j))
  have hv : (↑(range J) : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro k h₁ h₂
    obtain ⟨_,hl,hu⟩ := mem_filter.mp h₁
    obtain ⟨_,hl',hu'⟩ := mem_filter.mp h₂
    rcases lt_or_gt_of_ne hne with he|he
    · exact (h i j he (mem_range.mp hj)).not_ge (hl'.trans hu)
    exact (h j i he (mem_range.mp hi)).not_ge (hl.trans hu')
  have hs : (range J).biUnion S ⊆ bar a n := by
    intro k hk
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp hj).1
  have hh := (card_le_card hs).trans (bar_size a n).le
  rw [card_biUnion hv] at hh
  unfold share mass hits
  rw [sum_div_const]
  exact div_le_one_of_le₀ (by exact_mod_cast hh) (Nat.cast_nonneg _)

/-- A small rank window used as a row anchor can cost a fixed positive
part of the core. Consequently only boundedly many well separated shells
of arbitrarily small (but fixed) positive mass can fit above the core. -/
theorem Transfers.packing (h : Transfers T a n K θ) (hg : Axis T g)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (ha : θ ≤ α) (hc : α ≤ share a n g (-r) 0)
    (hL : ∀ i < J, 0 < L i ∧ 512*r ≤ L i)
    (hU : ∀ i < J, room a n g (16*U i))
    (hb : ∀ i < J, θ ≤ share a n g (L i) (U i))
    (hd : ∀ i j : ℕ, i < j → j < J → 512*U i ≤ L j) :
    J * α ≤ K := by
  let l := fun i => L i/16
  let u := fun i => 16 * U i
  have hv : ∀ i j : ℕ, i < j → j < J → u i < l j := by
    intro i j hij hj
    unfold u l
    linarith only [hd i j hij hj,(hL j hj).1]
  have hh : ∀ i ∈ range J, α ≤ K * share a n g (l i) (u i) := by
    intro i hi
    have ht := mem_range.mp hi
    exact hc.trans (h.shell hg (ha.trans hc) (hb i ht) hr (hL i ht).1 (hL i ht).2 (hU i ht))
  have hs := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum] at hs
  exact hs.trans (mul_le_of_le_one_right hK (shares_le_one a n J g hv))

end Directions.BandGap.Lift.Polar
