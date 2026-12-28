module

public import Directions.Classification.Escape28Rich

/-!
# Edges at bounded local multiplicity seldom use large angular groups

Index i ranges over the retained strips.  Their population is m i, their
angular budget is d i, and their weak population is w i.  The representative
set F i takes at least one of each L weak points within the strip.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {ι : Type*} {P : Finset ℂ} {I : Finset ι} {F : ι → Finset ℂ}
variable {m d w : ι → ℕ} {R U a L : ℕ}

theorem strip_weak {r m d w : ℕ} (hm : m ≤ 4*d) (hw : w ≤ L*r) (hd : a*L*R ≤ d) :
    a * (m*w) ≤ m*d + if R ≤ r then 4*a^2*L^2*r^2 else 0 := by
  by_cases h : a*w ≤ d
  · rw [show a*(m*w) = m*(a*w) by ring]
    exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
  have hh : d < a*L*r := lt_of_lt_of_le (lt_of_not_ge h)
    ((Nat.mul_le_mul_left a hw).trans_eq (by ring))
  have hl : R ≤ r := le_of_not_gt fun h' => hh.not_ge ((Nat.mul_le_mul_left _ h'.le).trans hd)
  rw [ite_eq_left hl]
  have hu := Nat.mul_le_mul_left a (Nat.mul_le_mul (hm.trans (Nat.mul_le_mul_left 4 hh.le)) hw)
  linarith only [hu,Nat.zero_le (m*d)]

theorem Family.weak_budget (h : Family P I F) (hr : 2 ≤ R)
    (hu : ∀ i ∈ I, (F i).card ≤ U)
    (hm : ∀ i ∈ I, m i ≤ 4*d i)
    (hw : ∀ i ∈ I, w i ≤ L*(F i).card)
    (hd : ∀ i ∈ I, a*L*R ≤ d i) :
    R * a * (∑ i ∈ I, m i * w i) ≤ R * (∑ i ∈ I, m i * d i) +
      4*a^2*L^2 * (18432*P.card^2 + 192*R*U*P.card) := by
  let J := I.filter fun i => R ≤ (F i).card
  have hj : J ⊆ I := filter_subset _ _
  have hs := (h.restrict hj).square hr (fun _ hi => (mem_filter.mp hi).2)
    (fun _ hi => hu _ (hj hi))
  have hb : a * (∑ i ∈ I, m i * w i) ≤ (∑ i ∈ I, m i * d i) +
      4*a^2*L^2 * (∑ i ∈ J, (F i).card^2) := by
    unfold J
    rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
    exact sum_le_sum fun i hi => strip_weak (hm _ hi) (hw _ hi) (hd _ hi)
  linarith only [Nat.mul_le_mul_left R hb,Nat.mul_le_mul_left (4*a^2*L^2) hs]

/-- Choose a large fixed a, then R, then n large relative to the maximum
strip population U.  All weak endpoints in large groups are thereby cheap. -/
theorem Family.weak (h : Family P I F) (hr : 2 ≤ R)
    (hu : ∀ i ∈ I, (F i).card ≤ U)
    (hm : ∀ i ∈ I, m i ≤ 4*d i)
    (hw : ∀ i ∈ I, w i ≤ L*(F i).card)
    (hd : ∀ i ∈ I, a*L*R ≤ d i)
    (sum : (∑ i ∈ I, m i * d i) ≤ 2*P.card^2)
    (hR : 73728*a^2*L^2 ≤ R) (hU : 768*a^2*L^2*U ≤ P.card) :
    a * (∑ i ∈ I, m i * w i) ≤ 4*P.card^2 := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < R)
  linarith only [h.weak_budget hr hu hm hw hd, Nat.mul_le_mul_left R sum,
    Nat.mul_le_mul_right (P.card^2) hR, Nat.mul_le_mul_right (R*P.card) hU]

end Directions.BandGap.Escape28
