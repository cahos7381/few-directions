/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoDrift
public import Frontier.Flows.DuoPatch

/-!
# A fixed gap of velocities gives nearly complete rectangles of contacts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable {P : Flow Ω} {ω : Ω} {T k W : ℕ} {i j t : ℤ} {ε : ℝ}

theorem drift_center (ht : 0<W) (hw : t.natAbs=W) (hi : |i| *(k+1:ℤ) ≤ (W:ℤ))
    (hs : |((P.rank ω t i:ℝ)-i)/t-P.speed ω i| < (1:ℝ)/(k+1)) :
    |(P.rank ω t i:ℝ)/t-P.speed ω i| < 2*((1:ℝ)/(k+1)) := by
  have h₁ : |(t:ℝ)| = W := by
    exact_mod_cast (Int.natCast_natAbs t).symm.trans (congrArg Nat.cast hw)
  have h₂ : |(i:ℝ)/t| ≤ (1:ℝ)/(k+1) := by
    rw [abs_div,h₁,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hi
  rw [sub_div] at hs
  rw [abs_lt] at hs ⊢
  rw [abs_le] at h₂
  constructor <;> linarith only [hs.1,hs.2,h₂.1,h₂.2]

theorem early_contact (hd : P.Travelling ω) (hs : P.Single ω) (ht : 0<W)
    (hi : ∀ t : ℤ, t.natAbs=W → |(P.rank ω t i:ℝ)/t-P.speed ω i| < 2*((1:ℝ)/(k+1)))
    (hj : ∀ t : ℤ, t.natAbs=W → |(P.rank ω t j:ℝ)/t-P.speed ω j| < 2*((1:ℝ)/(k+1)))
    (hh : 4*((1:ℝ)/(k+1)) < P.speed ω j - P.speed ω i) :
    P.contact ω i j ∈ Tail.axis W := by
  have hv : P.speed ω i < P.speed ω j := sub_pos.mp (lt_trans (by positivity) hh)
  have he (t : ℤ) (h : t.natAbs=W) :
      (P.rank ω t i:ℝ)/t < (P.rank ω t j:ℝ)/t := by
    linarith only [(abs_lt.mp (hi t h)).2,(abs_lt.mp (hj t h)).1,hh]
  rw [Tail.axis,mem_Icc]
  constructor
  · apply (hd.before hs hv _).mp
    have hh := he (-(W:ℤ)) (by simp)
    rw [Int.cast_neg,div_neg,div_neg,neg_lt_neg_iff,Int.cast_natCast,
      div_lt_div_iff_of_pos_right (by positivity)] at hh
    exact_mod_cast hh
  have hh := he (W:ℤ) (by simp)
  rw [Int.cast_natCast,div_lt_div_iff_of_pos_right (by positivity)] at hh
  have hu : P.rank ω W i < P.rank ω W j := by exact_mod_cast hh
  exact (lt_of_not_ge fun hc => hu.not_ge ((hd.before hs hv _).mpr hc).le).le

theorem Settled.mixed_window (hw : P.Settled ω) (hd : P.Travelling ω) (hs : P.Single ω)
    (hε : 0 < ε) (C q : ℕ) :
    ∃ d : ℕ, C+1 ≤ d ∧ ∀ᶠ T : ℕ in atTop, ∃ I ⊆ Tail.axis ((C+1)*T),
      q*(Tail.axis ((C+1)*T) \ I).card < T ∧
      ∀ i ∈ I, ∀ j ∈ I, ε ≤ |P.speed ω i - P.speed ω j| →
        P.contact ω i j ∈ Tail.axis (d*T) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  obtain ⟨N,hN⟩ := hw.window C q k
  let d := (k+1)*(C+1)
  have hc : C+1 ≤ d := by unfold d;rw [add_mul,one_mul];omega
  refine ⟨d,hc,?_⟩
  filter_upwards [hN,eventually_ge_atTop N,eventually_gt_atTop 0] with T hT ht h₀
  obtain ⟨I,hi,hq,hu⟩ := hT
  have hw : T ≤ d*T := by simpa using Nat.mul_le_mul_right T (show 1 ≤ d by omega)
  have hp (i) (him : i ∈ I) (t : ℤ) (h : t.natAbs=d*T) :
      |(P.rank ω t i:ℝ)/t-P.speed ω i| < 2*((1:ℝ)/(k+1)) := by
    have h₁ := hi him
    rw [Tail.axis,mem_Icc] at h₁
    have h₂ : |i| ≤ (((C+1)*T:ℕ):ℤ) := abs_le.mpr h₁
    have h₃ : |i| *(k+1:ℤ) ≤ ((d*T:ℕ):ℤ) := by
      apply le_trans (mul_le_mul_of_nonneg_right h₂ (show (0:ℤ) ≤ k+1 by omega))
      unfold d
      push_cast
      exact le_of_eq (by ring)
    exact drift_center (h₀.trans_le hw) h h₃ (hu i him t (h ▸ ht.trans hw))
  refine ⟨I,hi,hq,?_⟩
  intro i him j hjm hgap
  rcases le_abs.mp hgap with h|h
  · rw [hs.agree]
    exact early_contact hd hs (h₀.trans_le hw) (hp j hjm) (hp i him) (by linarith)
  exact early_contact hd hs (h₀.trans_le hw) (hp i him) (hp j hjm) (by linarith)

end Flow

end Directions.BandGap.Lift.Rank.Wild
