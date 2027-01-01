/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.RampMean

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

def bit (P : ℕ → Prop) (i : ℕ) := if P i then (1:ℝ) else 0

variable {a n : ℕ} {u v : ℝ} {f : ℕ → ℝ} {Q : ℕ → Prop}

theorem hit_bit (a n : ℕ) (P Q : ℕ → Prop) :
    (∑ i ∈ (bar a n).filter Q, bit P i) = hits (fun i => P i ∧ Q i) a n := by
  rw [sum_filter,hits_as_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : Q i <;> simp [hi,bit]

theorem mean_congr {F G : ℕ → ℝ} (h : ∀ i ∈ bar a n, F i = G i) :
    mean a n F = mean a n G := by rw [mean,mean,sum_congr rfl h]

theorem signed_congr {F G : ℕ → ℝ} (h : ∀ i ∈ bar a n, F i = G i) :
    signed a n Q F = signed a n Q G := by
  rw [signed_eq,signed_eq,mean_congr h]
  rw [sum_congr rfl (fun i hi => h i (mem_filter.mp hi).1)]

theorem mean_bit (a n : ℕ) (P : ℕ → Prop) : mean a n (bit P) = mass a n P := by
  rw [mass,mean,hits_as_sum];rfl

theorem signed_bit (P : ℕ → Prop) (h : Slice P) (a n : ℕ) (Q : ℕ → Prop) :
    |signed a n Q (bit P)| ≤ 2 * error Q a n := by
  rw [signed_eq,hit_bit,mean_bit,mul_comm]
  exact h.test a n Q

theorem ramp_step (huv : u < v) {x : ℝ} (h : x ≤ u ∨ v ≤ x) :
    ramp u v x = (if x ≤ u then 1 else 0) ∧
    ramp u v x = (if x < v then 1 else 0) := by
  rcases h with h|h
  · simp [ramp_left huv h,h,h.trans_lt huv]
  simp [ramp_right huv h,h.not_gt,(huv.trans_le h).not_ge]

theorem Controlled.of_sec {I : ℝ → Prop} {P : ℝ → ℝ} {D : ℝ}
    (S : Finset ℝ) (hI : ∀ {x y z}, I x → I y → x ≤ z → z ≤ y → I z)
    (h : ∀ x y : ℝ, I x → I y → x < y →
      (∀ z ∈ S, z ≤ x ∨ y ≤ z) → |sec P x y| ≤ D) :
    Controlled I P D := by
  apply controlled_finite S I P D hI
  intro x y hx hy hxy hs
  have hh := h x y hx hy hxy hs
  rwa [sec,abs_div,abs_of_pos (sub_pos.mpr hxy),div_le_iff₀ (sub_pos.mpr hxy)] at hh

theorem remainder_controlled (hf : Monotone f) (a n : ℕ) (Q : ℕ → Prop) :
    Controlled (fun _ => True) (remainder f a n Q) (2*error Q a n) := by
  apply Controlled.of_sec ((bar a n).image f) (by intros;trivial)
  intro x y _ _ hxy hs
  let P := fun i => f i ≤ x
  have hP : Slice P := fun _ _ _ _ hjk _ hk => (hf hjk).trans hk
  have he : ∀ i ∈ bar a n, ramp x y (f i) = bit P i := by
    intro i hi
    have h := (ramp_step hxy (hs _ (mem_image_of_mem f hi))).1
    by_cases ht : f i ≤ x <;> simpa [bit,P,ht] using h
  rw [sec_signed,signed_congr he]
  exact signed_bit P hP a n Q

theorem ramp_signed (hf : Monotone f) (a n : ℕ) (Q : ℕ → Prop) (huv : u < v) :
    |signed a n Q (fun i => ramp u v (f i))| ≤ 2 * error Q a n := by
  rw [←sec_signed]
  exact (remainder_controlled hf a n Q).bound trivial trivial huv

theorem ramp_change (hf : Monotone f) (a n : ℕ) (Q : ℕ → Prop)
    {x y ε : ℝ} (huv : u < v) (hxy : x < y) (hux : |u-x| ≤ ε) (hvy : |v-y| ≤ ε) :
    |signed a n Q (fun i => ramp u v (f i) - ramp x y (f i))| ≤
      8 * error Q a n * ε/(v-u) := by
  rw [signed_sub,←sec_signed,←sec_signed]
  have hh := (remainder_controlled hf a n Q).move (mul_nonneg (by norm_num) (error_nonneg ..))
    trivial trivial trivial trivial huv hxy hux hvy
  refine hh.trans (le_of_eq ?_)
  ring

end Directions.BandGap.Lift.Polar
