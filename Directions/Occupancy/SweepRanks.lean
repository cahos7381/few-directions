module

public import Directions.Occupancy.SweepVariation

/-!
# Sorting curves at a fixed column and tracking changes of order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

structure Frame (E : Finset α) where
  w : α → ℕ
  h : α → ℕ → ℝ
  y : ℕ → ℝ

namespace Frame

variable (a : Frame E)

def mass := ∑ e ∈ E, a.w e

def below (t : ℕ) (x : ℝ) := ∑ e ∈ E, if a.h e t < x then a.w e else 0

def above (t : ℕ) (x : ℝ) := ∑ e ∈ E, if x < a.h e t then a.w e else 0

def atMost (t : ℕ) (x : ℝ) := a.mass - a.above t x

def low (e : α) (t : ℕ) := a.below t (a.h e t)
def high (e : α) (t : ℕ) := a.atMost t (a.h e t)

def depth (t : ℕ) := ∑ e ∈ E, if a.h e t = a.y t then a.w e else 0

theorem balance (t : ℕ) : a.below t (a.y t) + a.depth t + a.above t (a.y t) = a.mass := by
  unfold below depth above mass
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rcases lt_trichotomy (a.h e t) (a.y t) with he|he|he
  · simp [he,ne_of_lt he,not_lt_of_ge he.le]
  · simp [he]
  · simp [he,ne_of_gt he,not_lt_of_ge he.le]

theorem narrow (ht : a.depth t ≤ k) (hk : 0 < k) (he : a.h e t = a.y t) :
    miss k (a.below t (a.y t)/k) (a.low e t) (a.high e t) = 0 := by
  rw [low,high,he]
  apply miss_zero (Nat.div_mul_le_self ..)
  rw [atMost,add_mul]
  have := a.balance t
  have := Nat.lt_div_mul_add (a := a.below t (a.y t)) hk
  omega

theorem between (hF : F ⊆ E)
    (hl : ∀ e ∈ F, b*k ≤ a.low e t+k) (hh : ∀ e ∈ F, a.high e t ≤ b*k+3*k) :
    ∑ e ∈ F, a.w e ≤ 4*k := by
  rcases F.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨u,hu,hu'⟩ := F.exists_min_image (fun e => a.h e t) he
  obtain ⟨v,hv,hv'⟩ := F.exists_max_image (fun e => a.h e t) he
  have huv : a.h u t ≤ a.h v t := hu' _ hv
  have hx : (∑ e ∈ F, a.w e) + a.low u t + a.above t (a.h v t) ≤ a.mass := by
    have hEq : (∑ e ∈ E, if e ∈ F then a.w e else 0) = ∑ e ∈ F, a.w e := by
      rw [←sum_filter,show E.filter (· ∈ F) = F by ext e;simp;exact fun h => hF h]
    rw [←hEq,low,below,above,mass,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro e _
    by_cases h : e ∈ F
    · simp [h,not_lt_of_ge (hu' e h),not_lt_of_ge (hv' e h)]
    simp only [ite_eq_right h,zero_add]
    split_ifs with h₁ h₂
    · exact (absurd (h₂.trans h₁) (not_lt_of_ge huv))
    all_goals omega
  have hm := hl _ hu
  have hn := hh _ hv
  rw [high,atMost] at hn
  omega

def Stable (n m : ℕ) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, travel (fun t => if a.h e t < a.h f t then 1 else 0) n ≤ m

theorem variation (hs : a.Stable n m) (he : e ∈ E) :
    travel (a.low e) n + travel (a.high e) n ≤ 2*m*a.mass := by
  have h (s : α → ℕ → Prop) (hc : ∀ f ∈ E, travel (fun t => if s f t then 1 else 0) n ≤ m) :
      travel (fun t => ∑ f ∈ E, if s f t then a.w f else 0) n ≤ m*a.mass := by
    apply (travel_sum E (fun f t => if s f t then a.w f else 0) n).trans
    rw [mass,mul_sum]
    apply sum_le_sum
    intro f hf
    have hh := Nat.mul_le_mul_left (a.w f) (hc f hf)
    rw [mul_comm m]
    simp only [travel,mul_sum,←gap_mul,mul_ite,mul_one,mul_zero] at hh
    exact hh
  have h₁ : travel (a.low e) n ≤ m*a.mass := h (fun f t => a.h f t < a.h e t) (fun f hf => hs f hf e he)
  have h₂ : travel (a.high e) n ≤ m*a.mass := by
    apply le_trans _ (h (fun f t => a.h e t < a.h f t) (hs e he))
    change _ ≤ travel (fun t => a.above t (a.h e t)) n
    unfold travel
    apply sum_le_sum
    intro t _
    simp only [high,atMost,gap]
    omega
  linarith

end Frame

end Sweep

end Directions
