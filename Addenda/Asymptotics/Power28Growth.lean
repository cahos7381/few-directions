module

public import Directions.Classification.Escape28Keep

/-!
# A scale with simultaneous bounds at all larger radii
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {ι : Type*} {u : ℕ → ℝ} {ρ : ℝ} {L R a b : ℕ}

/-- A jump can span any number of consecutive scales. -/
def jump (u : ℕ → ℝ) (ρ : ℝ) (i : ℕ) : Prop :=
  ∃ k ≤ i, ρ^(i+1-k)*u (i+1) < u k

def price (u : ℕ → ℝ) (ρ : ℝ) (M : ℕ) :=
  ∑ i ∈ range M, if jump u ρ i then 1 else (0 : ℕ)

theorem price_le (u : ℕ → ℝ) (ρ : ℝ) {k M : ℕ} (hk : k ≤ M) :
    price u ρ M ≤ price u ρ k + (M-k) := by
  induction M, hk using Nat.le_induction with
  | base => simp
  | succ M hk ih =>
    unfold price at *
    rw [sum_range_succ]
    split <;> omega

theorem price_mul (ha : Antitone u) (hr : 1 < ρ) (hn : ∀ j, 0 ≤ u j) (M : ℕ) :
    ρ^(price u ρ M) * u M ≤ u 0 := by
  have hp : 0 < ρ := zero_lt_one.trans hr
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    cases M with
    | zero => simp [price]
    | succ i =>
      by_cases hj : jump u ρ i
      · obtain ⟨k,hk,h⟩ := hj
        have he := price_le u ρ (hk.trans (Nat.le_succ i))
        apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le he) (hn _))
        rw [pow_add,mul_assoc]
        exact (mul_le_mul_of_nonneg_left h.le (by positivity)).trans
          (ih k (Nat.lt_succ_of_le hk))
      · have he : price u ρ (i+1) = price u ρ i := by
          unfold price
          rw [sum_range_succ,ite_eq_right hj,add_zero]
        rw [he]
        exact (mul_le_mul_of_nonneg_left (ha (Nat.le_succ _)) (by positivity)).trans
          (ih i (Nat.lt_succ_self i))

theorem price_bound (ha : Antitone u) (hr : 1 < ρ)
    (hl : ∀ j, 1 ≤ u j) (hh : u 0 ≤ ρ^R) (M : ℕ) : price u ρ M ≤ R := by
  have hp : 0 < ρ := zero_lt_one.trans hr
  have hh' := price_mul ha hr (fun i => zero_le_one.trans (hl i)) M
  by_contra! he
  exact (pow_lt_pow_right₀ hr he).not_ge
    ((le_mul_of_one_le_right (by positivity) (hl M)).trans (hh'.trans hh))

def jumps (E : Finset ι) (f : ι → ℕ → ℝ) (ρ : ℝ) (i : ℕ) :=
  E.filter fun x => jump (f x) ρ i

theorem jumps_sum (E : Finset ι) (f : ι → ℕ → ℝ)
    (ha : ∀ x ∈ E, Antitone (f x)) (hr : 1 < ρ)
    (hl : ∀ x ∈ E, ∀ j, 1 ≤ f x j) (hh : ∀ x ∈ E, f x 0 ≤ ρ^R) (M : ℕ) :
    ∑ i ∈ range M, (jumps E f ρ i).card ≤ E.card*R := by
  simp_rw [jumps,card_filter]
  rw [sum_comm,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x hx => price_bound (ha x hx) hr (hl x hx) (hh x hx) M

theorem pick (E : Finset ι) (f : ι → ℕ → ℝ)
    (ha : ∀ x ∈ E, Antitone (f x)) (hr : 1 < ρ)
    (hl : ∀ x ∈ E, ∀ j, 1 ≤ f x j) (hh : ∀ x ∈ E, f x 0 ≤ ρ^R)
    (hL : 0 < L) (hcost : a*(E.card*R) ≤ L*b) (M : ℕ) :
    ∃ i ∈ Ico M (M+L), a*(jumps E f ρ i).card ≤ b := by
  have h := jumps_sum E f ha hr hl hh (M+L)
  have hs : Ico M (M+L) ⊆ range (M+L) := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have hq : ∑ i ∈ Ico M (M+L), (jumps E f ρ i).card ≤ E.card*R :=
    (sum_le_sum_of_subset hs).trans h
  by_contra! he
  have ht : (∑ _ ∈ Ico M (M+L), b) < ∑ i ∈ Ico M (M+L), a*(jumps E f ρ i).card :=
    sum_lt_sum_of_nonempty ⟨M,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩ he
  rw [← mul_sum,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,smul_eq_mul] at ht
  exact ht.not_ge ((Nat.mul_le_mul_left a hq).trans hcost)

end Directions.BandGap.Escape28.Power28

