/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeSpeeds

public import Lift30.Ranks.TailMajority

/-!
# A normalized row provides both the sweep and the arithmetic obstruction
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap

variable {g : Grid ℤ} {v u τ : ℤ → ℝ}

structure RankInput (g : Grid ℤ) (v u τ : ℤ → ℝ) : Prop where
  speed : ∀ i, |v i| ≤ 1
  injective : Function.Injective v
  diffuse : Diffuse v
  position : ∃ b : ℝ, ∀ i, |u i| ≤ 2*|(i:ℝ)|+b
  calendar : ∃ b : ℝ, ∀ j : ℤ, |(j:ℝ)| ≤ 2*|τ j|+b
  crossing : ∀ i k, i ≠ k → u k - u i = τ (g.hit i k)*(v k - v i)
  movement : ∀ j i, |g.rank j i - i| ≤ |j|+1
  bounded : ∃ B : ℕ, ∀ r : ℕ, LineBound ((ranks r).image (point v u)) B

theorem abs_of_mem_ranks {r : ℕ} {i : ℤ} (hi : i ∈ ranks r) : |i| ≤ (r:ℤ) :=
  abs_le.mpr (mem_Icc.mp hi)

theorem mem_axis_of_abs {r : ℕ} {i : ℤ} (hi : |i| ≤ (r:ℤ)) : i ∈ axis r :=
  mem_Icc.mpr (abs_le.mp hi)

theorem RankInput.local_of_separated (h : RankInput g v u τ) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℕ, ∀ᶠ r in atTop, ∀ a ∈ (ranks r) ×ˢ (ranks r),
      ¬ close v δ a → localPair g (c*r) a := by
  obtain ⟨b,hu⟩ := h.position
  obtain ⟨d,hτ⟩ := h.calendar
  obtain ⟨R,hR⟩ := exists_nat_gt (max b d)
  obtain ⟨A,hA⟩ := exists_nat_gt (2*(6/δ)+1)
  refine ⟨A+2,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1] with r hr hr' a ha hδ
  obtain ⟨hi,hk⟩ := mem_product.mp ha
  have hb : max b d ≤ (r:ℝ) := hR.le.trans (Nat.cast_le.mpr hr)
  have hr0 : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hpos (i) (hi : i ∈ ranks r) : |u i| ≤ 3*(r:ℝ) := by
    have h' : |(i:ℝ)| ≤ (r:ℝ) := by exact_mod_cast abs_of_mem_ranks hi
    linarith only [hu i,h',(max_le_iff.mp hb).1]
  have hdiff : δ ≤ |v a.2-v a.1| := le_of_not_gt hδ
  have hne : a.1 ≠ a.2 := by
    intro he
    rw [he,sub_self,abs_zero] at hdiff
    exact hd.not_ge hdiff
  let j := g.hit a.1 a.2
  have hc : |τ j| * δ ≤ 6*(r:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans
    rw [← abs_mul,← h.crossing a.1 a.2 hne]
    linarith only [abs_sub (u a.2) (u a.1),hpos a.1 hi,hpos a.2 hk]
  have hj : |τ j| ≤ 6/δ * (r:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hd).mpr hc
  have hj' : |j| ≤ ((A*r : ℕ) : ℤ) := by
    have ht : |(j:ℝ)| ≤ (A:ℝ)*r := by
      linarith only [hτ j,hj,(max_le_iff.mp hb).2,mul_le_mul_of_nonneg_right hA.le hr0]
    exact_mod_cast ht
  have hj'' : |j| ≤ (((A+2)*r : ℕ) : ℤ) :=
    hj'.trans (by exact_mod_cast Nat.mul_le_mul_right r (Nat.le_add_right A 2))
  have hm (i) (hi : i ∈ ranks r) : g.rank j i ∈ axis ((A+2)*r) := by
    apply mem_axis_of_abs
    have hw := h.movement j i
    have hv : |g.rank j i| ≤ |g.rank j i-i|+|i| := by
      simpa only [sub_add_cancel] using abs_add_le (g.rank j i-i) i
    push_cast at hj' ⊢
    linarith only [hw,hv,hj',abs_of_mem_ranks hi,
      (show (1:ℤ) ≤ r by exact_mod_cast hr')]
  exact ⟨hne,mem_axis_of_abs hj'',hm _ hi,hm _ hk⟩

theorem RankInput.sweep (h : RankInput g v u τ) : Sweep g ranks := by
  refine ⟨ranks_card,?_,?_⟩
  · intro r i hi
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply mem_Icc.mpr
    omega
  obtain ⟨δ,hd,ht⟩ := h.diffuse.few_pairs h.speed
  obtain ⟨c,hc⟩ := h.local_of_separated hd
  refine ⟨c,?_⟩
  filter_upwards [ht,hc] with r hr hcr
  apply le_trans _ hr
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  obtain ⟨ha,hh⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,of_not_not fun hn => hh (hcr a ha hn)⟩

variable {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ} {Q : ℤ → K × K}

theorem RankInput.contra (h : RankInput g v u τ)
    (he : Exhausts (fun N i => Exterior N (Q i)))
    (hs : Scarce g (fun N i => Exterior N (Q i)))
    (hf : ∀ N : ℕ, FiniteTight ranks Q N) (ha : ArchTight ranks Q σ)
    (C : Chart) (hr : ∀ r : ℕ, C.onSet σ Q (point v u) (ranks r)) : False := by
  obtain ⟨b,hu⟩ := h.position
  exact h.sweep.contra he hs
    (rank_scarcity hf ha h.injective h.speed hu h.bounded C hr)

end Directions.BandGap.Lift.Tail
