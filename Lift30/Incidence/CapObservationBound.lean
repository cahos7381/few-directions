/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapObservationCount

/-!
# A linear number of observation records forces many observers on one conic
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Corners Grid Views Views.Spread Dilations Observers

namespace CapSample

variable {P O : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {V : ℕ → Finset ℂ}
    {B C r c i j : ℕ} {x y : ℂ}

theorem many_points (h : CapSample P O I T V B)
    (hr : obsThreshold B C ≤ r) (hi : I.card ≤ C*r) (hm : r^2 ≤ C*Spread.mass I V) :
    LineBound.limit B (2^21*(B+1)^3*C^30) < P.card := by
  have he : Spread.mass I V ≤ I.card*P.card := by
    unfold Spread.mass
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i h' => card_le_card (h.sub _ h')
  have hr' : 0 < r := lt_of_lt_of_le (Nat.succ_pos _) hr
  have hl : r ≤ C^2*P.card := by
    apply Nat.le_of_mul_le_mul_right _ hr'
    linarith only [hm,Nat.mul_le_mul_left C (he.trans (Nat.mul_le_mul_right P.card hi))]
  by_contra! hh
  exact (show C^2*LineBound.limit B (2^21*(B+1)^3*C^30) < r from hr).not_ge
    (hl.trans (Nat.mul_le_mul_left _ hh))

theorem parallel_small (h : CapSample P O I T V B)
    (hr : obsThreshold B C ≤ r) (hn : P.card ≤ C*r)
    (hi : I.card ≤ C*r) (hm : r^2 ≤ C*Spread.mass I V) :
    2*C^3*work P P (Sift.signed (edge I T)) < r^3 := by
  have hu := h.many_points hr hi hm
  have hp : 0 < P.card := (Nat.zero_le _).trans_lt hu
  have ha := h.bound.energy_decay hu
  have he := h.bound.energy_bound (Sift.valid P (edge I T))
  by_contra! ht
  have hg : P.card^15 ≤ C^15*(2*C^3*work P P (Sift.signed (edge I T)))^5 :=
    (Nat.pow_le_pow_left hn 15).trans (by
      rw [mul_pow,show r^15 = (r^3)^5 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 5))
  linarith only [hg,Nat.mul_le_mul_left (2^5*C^30) he,
    Nat.mul_lt_mul_of_pos_left ha (pow_pos hp 12)]

/-- Two rows with nonparallel bases match on many observers. All three
directions are used for the conic, only the first two for parallel bases. -/
theorem rich_pair (h : CapSample P O I T V B)
    (hr : obsThreshold B C ≤ r) (hn : P.card ≤ C*r)
    (hi : I.card ≤ C*r) (hm : r^2 ≤ C*Spread.mass I V)
    (hk : (observations I T V).card ≤ C*r) :
    ∃ i ∈ I, ∃ j ∈ I, skew T i j ∧ r ≤ 2*C^5*(shared T V i j).card := by
  have hr' : 0 < r := lt_of_lt_of_le (Nat.succ_pos _) hr
  have hc := Nat.pos_of_mul_pos_right ((pow_pos hr' 2).trans_le hm)
  let c := (r-1)/(2*C^5)
  have hl : 2*C^5*c < r := by
    have := Nat.mul_div_le (r-1) (2*C^5)
    unfold c
    omega
  by_contra! he
  have hs : ∀ i ∈ I, ∀ j ∈ I, skew T i j → (shared T V i j).card ≤ c := by
    intro i hi j hj hd
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [mul_comm]; have := he _ hi _ hj hd; omega)
  let W := work P P (Sift.signed (edge I T))
  have ht : (Spread.mass I V)^2 ≤ C*r*(c*(C*r)^2 + W) := by
    apply (h.total hs).trans
    exact Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hi _)) _)
  have hw : 2*C^3*W < r^3 := h.parallel_small hr hn hi hm
  linarith only [Nat.pow_le_pow_left hm 2,Nat.mul_le_mul_left (C^2) ht,
    Nat.mul_lt_mul_of_pos_right hl (pow_pos hr' 3),Nat.mul_lt_mul_of_pos_right hw hr']

theorem conic (h : CapSample P O I T V B)
    (hr : obsThreshold B C ≤ r) (hn : P.card ≤ C*r)
    (hi : I.card ≤ C*r) (hm : r^2 ≤ C*Spread.mass I V)
    (hk : (observations I T V).card ≤ C*r) :
    ∃ X ⊆ O, OnConic X ∧ r ≤ 2*C^5*X.card := by
  obtain ⟨i,h₁,j,h₂,hd,he⟩ := h.rich_pair hr hn hi hm hk
  obtain ⟨hs,hc⟩ := h.shared_conic h₁ h₂ hd
  exact ⟨_,hs,hc,he⟩

end CapSample

end Directions.BandGap.Lift

