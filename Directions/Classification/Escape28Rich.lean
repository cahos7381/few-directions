module

public import Directions.Classification.Escape28Incidence

/-!
# Rich chains and the second moment above a cutoff
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {ι : Type*} {P : Finset ℂ} {I : Finset ι} {F : ι → Finset ℂ} {R U : ℕ}

theorem rich_budget {m n : ℕ} (hn : 0 < n) (hr : 2 ≤ R)
    (h : ∀ k : ℕ, 0 < k → k^2*(R*m) ≤ k^2*m + 3*k^3*n + m^2) :
    R^3*m ≤ 2304*n^2 + 24*R^2*n := by
  by_cases hh : R*m ≤ 24*n
  · have hc := Nat.mul_le_mul_left (R^2) hh
    linarith [Nat.zero_le (n^2)]
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at hh)
  let k := R*m/(12*n)
  have hk : 0 < k := Nat.div_pos (by omega) (by positivity)
  have hk₁ : 12*n*k ≤ R*m := Nat.mul_div_le _ _
  have hk₂ : R*m ≤ 24*k*n := by
    have hd : R*m < (k+1)*(12*n) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self k)
    linarith [Nat.mul_le_mul_right n (show 1 ≤ k from hk)]
  have h₁ : k^2*R ≤ 4*m := by
    apply Nat.le_of_mul_le_mul_right _ hm
    linarith only [h k hk,Nat.mul_le_mul_left (k^2) hk₁,
      Nat.mul_le_mul_left (k^2*m) hr]
  have h₂ := Nat.mul_le_mul_right R (Nat.pow_le_pow_left hk₂ 2)
  have h₃ := Nat.mul_le_mul_right (576*n^2) h₁
  apply Nat.le_of_mul_le_mul_right _ hm
  linarith [Nat.zero_le (24*R^2*n*m)]

theorem Family.rich (h : Family P I F) (hr : 2 ≤ R) (hl : ∀ i ∈ I, R ≤ (F i).card) :
    R^3*I.card ≤ 2304*P.card^2 + 24*R^2*P.card := by
  rcases I.eq_empty_or_nonempty with hi|⟨i,hi⟩
  · simp [hi]
  have hn : 0 < P.card := lt_of_lt_of_le (by omega : 0 < R)
    ((hl i hi).trans (card_le_card (h.sub _ hi)))
  apply rich_budget hn hr
  intro k hk
  refine (Nat.mul_le_mul_left (k^2) ?_).trans (h.incidence hk)
  have hh := sum_le_sum (s := I) (f := fun _ => R) (g := fun i => (F i).card) hl
  simpa only [sum_const,smul_eq_mul,mul_comm] using hh

theorem Family.single (h : Family P I F) (hr : 2 ≤ R) (hl : ∀ i ∈ I, R ≤ (F i).card)
    (hu : ∀ i ∈ I, (F i).card ≤ 2*R) :
    R * (∑ i ∈ I, (F i).card^2) ≤ 9216*P.card^2 + 96*R^2*P.card := by
  have hc : (∑ i ∈ I, (F i).card^2) ≤ I.card * (2*R)^2 := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul I (fun i => (F i).card^2)
      ((2*R)^2) (fun i hi => Nat.pow_le_pow_left (hu i hi) 2)
  linarith only [Nat.mul_le_mul_left R hc,h.rich hr hl]

/-- An added correction term permits induction over dyadic lower endpoints. -/
theorem Family.square_aux {I : Finset ι} {R : ℕ} (h : Family P I F) (hr : 2 ≤ R) (hru : R ≤ U)
    (hl : ∀ i ∈ I, R ≤ (F i).card) (hu : ∀ i ∈ I, (F i).card ≤ U) :
    R * (∑ i ∈ I, (F i).card^2) + 96*R^2*P.card ≤
      18432*P.card^2 + 192*R*U*P.card := by
  by_cases hcut : 2*R ≤ U
  · let J := I.filter fun i => (F i).card < 2*R
    let K := I.filter fun i => ¬ (F i).card < 2*R
    have hj : J ⊆ I := filter_subset _ _
    have hk : K ⊆ I := filter_subset _ _
    have he : (∑ i ∈ J, (F i).card^2) + (∑ i ∈ K, (F i).card^2) =
        ∑ i ∈ I, (F i).card^2 := sum_filter_add_sum_filter_not _ _ _
    have hs := (h.restrict hj).single hr (fun _ hi => hl _ (hj hi))
      (fun _ hi => (mem_filter.mp hi).2.le)
    have ht := (h.restrict hk).square_aux (R := 2*R) (by omega) hcut
      (fun _ hi => le_of_not_gt (mem_filter.mp hi).2) (fun _ hi => hu _ (hk hi))
    rw [← he]
    linarith only [hs,ht]
  · have hs := h.single hr hl (fun i hi => (hu i hi).trans (by omega))
    linarith [Nat.mul_le_mul_right (R*P.card) hru,Nat.zero_le (P.card^2)]
termination_by U-R
decreasing_by omega

theorem Family.square (h : Family P I F) (hr : 2 ≤ R)
    (hl : ∀ i ∈ I, R ≤ (F i).card) (hu : ∀ i ∈ I, (F i).card ≤ U) :
    R * (∑ i ∈ I, (F i).card^2) ≤ 18432*P.card^2 + 192*R*U*P.card := by
  rcases I.eq_empty_or_nonempty with hi|⟨i,hi⟩
  · simp [hi]
  exact (Nat.le_add_right _ _).trans (h.square_aux hr ((hl _ hi).trans (hu _ hi)) hl hu)

end Directions.BandGap.Escape28
