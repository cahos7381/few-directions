/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverRoom

/-!
# Contacts with the faster partner occur in linear time
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Flow

open MeasureTheory Topology Function Average

variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {d i j k : ℤ}
  {v : ℤ → ℝ} {u r : ℝ} {a M : ℕ}


theorem ahead (hd : P.Travelling ω) (hs : P.Single ω) (hv : P.speed ω i < P.speed ω j)
    (hi : i < j) (M : ℕ) : P.rank ω M i ≤ P.rank ω M j := by
  by_contra! h
  have h₁ := (hd.before hs hv 0).mpr ((Int.natCast_nonneg M).trans
    ((hd.before hs hv M).mp h))
  rw [P.initial,P.initial] at h₁
  omega

theorem behind (hd : P.Travelling ω) (hs : P.Single ω) (hv : P.speed ω i < P.speed ω j)
    (hi : j < i) (M : ℕ) : P.rank ω (-M) j < P.rank ω (-M) i := by
  apply (hd.before hs hv (-M)).mpr
  apply (neg_nonpos.mpr (Int.natCast_nonneg M)).trans
  apply (hd.before hs hv 0).mp
  rwa [P.initial,P.initial]

theorem fast_cone (hd : P.Travelling ω) (hs : P.Single ω)
    (hw : Windows (P.grid ω) (P.speed ω) (P.speed ω))
    (hj : P.speed ω 0 < P.speed ω j) (hy : P.speed ω j < P.speed ω d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ i : ℤ,
      P.speed ω 0 = P.speed ω i → |(i:ℝ)| < ε*n → (P.contact ω i d).natAbs ≤ n := by
  let ε := min ((P.speed ω j - P.speed ω 0)/2) ((P.speed ω d - P.speed ω j)/8)
  have he : 0 < ε := by unfold ε; exact lt_min (by linarith) (by linarith)
  have h₁ : P.speed ω 0 < P.speed ω j - ε := by
    have : ε ≤ (P.speed ω j-P.speed ω 0)/2 := min_le_left _ _
    linarith
  have h₂ : 8*ε ≤ P.speed ω d-P.speed ω j := by
    have : ε ≤ (P.speed ω d-P.speed ω j)/8 := min_le_right _ _
    linarith
  obtain ⟨N,hf,hb⟩ := hw j ε he
  obtain ⟨K,hK⟩ := (hd.grid hs).drifts.accurate d he
  refine ⟨ε,he,?_⟩
  filter_upwards [hf ε (2*ε) he (by linarith),hb ε (2*ε) he (by linarith),
    eventually_ge_atTop N,eventually_ge_atTop K,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (|(d:ℝ)|/ε))]
    with n hq hr hN hk hlarge i hi hsmall
  obtain ⟨q,hq,hq',hqv,hqa⟩ := hq
  obtain ⟨k,hk₁,hk₂,hkv,hka⟩ := hr
  have hd' := abs_lt.mp ((div_lt_iff₀ he).mp hlarge)
  have hgap := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) n)
  have hv : P.speed ω i < P.speed ω d := by rw [←hi];exact hj.trans hy
  have hqi : i < q := by exact_mod_cast ((abs_lt.mp hsmall).2.trans hq)
  have hki : -k < i := by
    have h : -(k:ℝ) < i := by linarith [(abs_lt.mp hsmall).1]
    exact_mod_cast h
  have hqv' : P.speed ω i < P.speed ω q := by linarith [(abs_le.mp hqv).1]
  have hkv' : P.speed ω i < P.speed ω (-k) := by linarith [(abs_le.mp hkv).1]
  have hz₁ := hqa n (by simpa using hN)
  have hz₂ := hka (-n) (by simpa using hN)
  have hy₁ := hK n (by simpa using hk)
  have hy₂ := hK (-n) (by simpa using hk)
  simp only [grid,Int.cast_natCast,Int.cast_neg,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hz₁ hz₂ hy₁ hy₂
  have ht₁ : P.rank ω n q < P.rank ω n d := by
    apply Int.cast_lt (R:=ℝ) |>.mp
    linarith only [(abs_le.mp hz₁).2,(abs_le.mp hy₁).1,hd'.1,hq',hgap,
      (abs_nonneg (d:ℝ)),(abs_lt.mp hsmall).1,(abs_lt.mp hsmall).2]
  have ht₂ : P.rank ω (-n) d < P.rank ω (-n) (-k) := by
    apply Int.cast_lt (R:=ℝ) |>.mp
    linarith only [(abs_le.mp hz₂).1,(abs_le.mp hy₂).2,hd'.2,hk₂,hgap,
      (abs_nonneg (d:ℝ)),(abs_lt.mp hsmall).1,(abs_lt.mp hsmall).2]
  have hb' := (hd.before hs hv (-n)).mp (ht₂.trans (behind hd hs hkv' hki n))
  have hf' : ¬(n:ℤ) ≤ P.contact ω i d :=
    fun hl => (ahead hd hs hqv' hqi n).not_gt (ht₁.trans ((hd.before hs hv n).mpr hl))
  omega

theorem fast_exists (hd : P.Travelling ω) (hs : P.Single ω)
    (hw : Windows (P.grid ω) (P.speed ω) (P.speed ω))
    (hj : P.speed ω 0 < P.speed ω j) (hy : P.speed ω j < P.speed ω d)
    (hc : P.Swap ω 0 0 d) : ∃ a, 0 < a ∧ P.Fast ω a 0 0 d := by
  obtain ⟨ε,he,hcone⟩ := fast_cone hd hs hw hj hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcone
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  let a := N+K+1
  have ha : 0 < a := by unfold a; omega
  have hka : (K:ℝ) ≤ a := by exact_mod_cast (show K ≤ a by unfold a; omega)
  have he' : 1 < ε*a := by rw [mul_comm];exact (div_lt_iff₀ he).mp (hK.trans_le hka)
  refine ⟨a,ha,?_⟩
  intro i s hi hs'
  rw [P.initial,P.initial,sub_zero,sub_zero,← hs.contact_of hs']
  by_cases hzero : i = 0
  · subst i
    rw [hs.contact_of hc]
    simp
  have hp : 0 < i.natAbs := Int.natAbs_pos.mpr hzero
  apply hN _ ((show N ≤ a by unfold a;omega).trans (Nat.le_mul_of_pos_right a hp)) i hi
  rw [Nat.cast_mul,←mul_assoc]
  have h₁ : |(i:ℝ)| = i.natAbs := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [h₁]
  exact lt_mul_of_one_lt_left (by positivity) he'

end Directions.BandGap.Lift.Rank.Wild.Flow
