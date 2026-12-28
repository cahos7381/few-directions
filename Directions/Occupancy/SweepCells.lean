module

public import Directions.Occupancy.SweepBands

/-!
# A cell uses at most five bands of mass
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

namespace Frame

variable (a : Frame E)

variable {A : Finset ℕ} {c : ℕ × ℕ}

theorem pay (hj : i ≤ j) (hF : F ⊆ E) (hf : ∀ e ∈ F,
    k ≤ a.cost k b e i ∧ ∃ t, i ≤ t ∧ t ≤ j ∧ a.cost k b e t = 0) :
    a.spent k b i + (∑ e ∈ F, a.w e)*k ≤ a.spent k b j := by
  have he : (∑ e ∈ E, if e ∈ F then a.w e else 0) = ∑ e ∈ F, a.w e := by
    rw [←sum_filter,show E.filter (· ∈ F) = F by ext e;simp;exact fun h => hF h]
  rw [←he,spent,spent,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases h : e ∈ F
  · rw [ite_eq_left h,←mul_add]
    apply Nat.mul_le_mul_left
    obtain ⟨hu,t,ht,ht',hz⟩ := hf e h
    have hc := travel_bound (a.cost k b e) ht
    rw [hz,gap] at hc
    exact le_trans (by omega) (travel_mono _ ht')
  rw [ite_eq_right h,zero_mul,add_zero]
  exact Nat.mul_le_mul_left _ (travel_mono _ hj)

theorem cell (hk : 0 < k) (hA : ∀ t ∈ A, a.depth t ≤ k ∧ a.label k t = c)
    (hF : F ⊆ E) (hf : ∀ e ∈ F, ∃ t ∈ A, a.h e t = a.y t) :
    ∑ e ∈ F, a.w e ≤ 5*k := by
  rcases A.eq_empty_or_nonempty with h|h
  · have : F = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
      obtain ⟨_,ht,_⟩ := hf e he
      simp [h] at ht
    simp [this]
  obtain ⟨i,hi,hi'⟩ := A.exists_min_image id h
  obtain ⟨j,hj,hj'⟩ := A.exists_max_image id h
  have hx (t) (ht : t ∈ A) : a.band k t = c.1 ∧ a.spent k c.1 t / k^2 = c.2 := by
    have hh := (hA t ht).2
    have h₁ : a.band k t = c.1 := congrArg Prod.fst hh
    exact ⟨h₁,h₁ ▸ (congrArg Prod.snd hh : a.spent k (a.band k t) t/k^2 = c.2)⟩
  let G := F.filter (fun e => a.cost k c.1 e i < k)
  have hG : (∑ e ∈ G, a.w e) ≤ 4*k := by
    exact a.between ((filter_subset ..).trans hF) (b := c.1) (t := i)
      (fun _ he => (near (mem_filter.mp he).2).1) (fun _ he => (near (mem_filter.mp he).2).2)
  have h₁ := a.pay (k := k) (b := c.1) (show i ≤ j from hi' j hj)
    (show F \ G ⊆ E from sdiff_subset.trans hF) (by
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      obtain ⟨t,ht,hz⟩ := hf _ he
      refine ⟨le_of_not_gt fun h => hn (mem_filter.mpr ⟨he,h⟩),t,hi' _ ht,hj' _ ht,?_⟩
      rw [cost,←(hx _ ht).1]
      exact a.narrow (hA t ht).1 hk hz)
  have h₂ := Nat.lt_div_mul_add (a := a.spent k c.1 j) (pow_pos hk 2)
  rw [(hx _ hj).2,←(hx _ hi).2] at h₂
  have h₃ := Nat.div_mul_le_self (a.spent k c.1 i) (k^2)
  have h₄ : (∑ e ∈ F \ G, a.w e) ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [pow_two] at h₂ h₃
    omega
  have := sum_sdiff (show G ⊆ F from filter_subset ..) (f := a.w)
  omega

end Frame

end Sweep

end Directions
