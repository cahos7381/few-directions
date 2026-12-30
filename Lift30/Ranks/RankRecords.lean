/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRuns

/-!
# A lower comparison and few bad origins force bounded average growth
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

theorem large_record {a : ℕ → ℝ} (h : ¬BddAbove (Set.range a)) (N : ℕ) (L : ℝ) :
    ∃ n > N, L < a n ∧ ∀ k ≤ n, a k ≤ a n := by
  obtain ⟨M,hM,hm⟩ := ((Set.finite_Iic N).image a).bddAbove.exists_ge L
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := not_bddAbove_iff.mp h M
  have he : ∃ k, M < a k := ⟨n,hn⟩
  let m := Nat.find he
  have hl : M < a m := Nat.find_spec he
  refine ⟨m,?_,hM.trans_lt hl,?_⟩
  · by_contra! hh
    exact hl.not_ge (hm _ ⟨m,hh,rfl⟩)
  intro k hk
  rcases hk.eq_or_lt with rfl|hkm
  · exact le_rfl
  exact (le_of_not_gt (Nat.find_min he hkm)).trans hl.le

def Light (u f : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ Good u f C N 0 ∧
    ∀ᶠ n in atTop, (loss (Good u f C N) n:ℝ) ≤ ε*n

theorem Light.bound {u f : ℕ → ℝ} {c C : ℝ} (h : Light u f C) (hu : Monotone u)
    (hc : 0 < c) (hC : 0 < C) (he : ∀ᶠ n in atTop, c*f n ≤ u n-u 0) :
    BddAbove (Set.range (fun n => f n / (n:ℝ))) := by
  let ε := c/(4*C)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN,h₀,hb⟩ := h ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (he.and hb)
  let L := max (C*f N) 0
  have hL : 0 ≤ L := le_max_right ..
  by_contra hn
  obtain ⟨n,hn',hl,hr⟩ := large_record hn M (2*L/c)
  obtain ⟨h₁,h₂⟩ := hM n hn'.le
  let R := f n / (n:ℝ)
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR : 0 ≤ R := (show 0 ≤ 2*L/c by positivity).trans hl.le
  have hrec (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : f k ≤ R*k :=
    (div_le_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)).mp (hr k hkn)
  have hU := h₀.prefix hu hC hR hL (le_max_left ..) hN hrec
  have hz : f n = R*(n:ℝ) := (div_mul_cancel₀ _ hpos.ne').symm
  have hw := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*C*R by positivity)
  have hp : 4*C*ε = c := mul_div_cancel₀ _ (show 4*C ≠ 0 by positivity)
  rw [hz] at h₁
  have hh : 2*L < R*c := (div_lt_iff₀ hc).mp hl
  linarith only [hU,h₁,hw,congrArg (fun x => R*n*x) hp,mul_lt_mul_of_pos_right hh hpos]

theorem Light.linear {u f : ℕ → ℝ} {c C : ℝ} (h : Light u f C) (hu : Monotone u)
    (hc : 0 < c) (hC : 0 < C) (he : ∀ᶠ n in atTop, c*f n ≤ u n-u 0) :
    ∃ R : ℝ, ∀ᶠ n in atTop, u n-u 0 ≤ R*n := by
  obtain ⟨M,hM⟩ := h.bound hu hc hC he
  obtain ⟨N,hN,hg,_⟩ := h 1 zero_lt_one
  refine ⟨C*M,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht := hg n hn
  rw [zero_add] at ht
  have hh : f n / n ≤ M := hM ⟨n,rfl⟩
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))).mp hh) hC.le)

end Directions.BandGap.Lift.Rank
