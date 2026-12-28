module

public import Directions.Occupancy.SweepFive

/-!
# Summing the costs of cells with bounded ties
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

variable {a} {T : α → Finset ℕ} {A : Finset ℕ} {d r : α → ℕ} {R : ℕ}

structure Readings (a : Frame E) (T : α → Finset ℕ) (d r : α → ℕ) (n : ℕ) : Prop where
  sub : ∀ e ∈ E, T e ⊆ range n
  hit : ∀ e ∈ E, ∀ t ∈ T e, a.h e t = a.y t
  five : Five E T r
  width : ∀ e ∈ E, 0 < a.w e
  copies : ∀ e ∈ E, 0 < r e
  size : ∀ e ∈ E, d e ≤ a.w e
  power : ∀ e ∈ E, (d e)^5*r e ≤ (a.w e)^4

variable {U : α → Finset ℕ} {c : ℕ × ℕ}

theorem Readings.fit (h : a.Readings T d r n) (hU : ∀ e ∈ E, U e ⊆ T e)
    (hA : ∀ t ∈ A, a.depth t ≤ R^5 ∧ a.label (R^5) t = c)
    (hs : ∀ e ∈ E, U e ⊆ A) (hr : 0 < R) :
    (∑ e ∈ E, d e * (U e).card) ≤ 37*A.card*R^4+40*R^5 := by
  let F := E.filter fun e => (U e).Nonempty
  have hF : F ⊆ E := filter_subset ..
  have h₁ (e) (he : e ∈ F) : ∃ t ∈ A, a.h e t = a.y t := by
    obtain ⟨he,⟨t,ht⟩⟩ := mem_filter.mp he
    exact ⟨t,hs e he ht,h.hit e he t (hU e he ht)⟩
  have h₂ := a.cell (pow_pos hr 5) hA hF h₁
  rw [←sum_subset hF (fun e he hn => by
    have h₃ : ¬(U e).Nonempty := fun hh => hn (mem_filter.mpr ⟨he,hh⟩)
    rw [not_nonempty_iff_eq_empty.mp h₃,card_empty,mul_zero])]
  exact (h.five.mono hF (fun _ he => hU _ (hF he))).local_bound (fun _ he => hs _ (hF he))
    (fun _ he => h.width _ (hF he)) (fun _ he => h.copies _ (hF he))
    (fun _ he => h.size _ (hF he)) (fun _ he => h.power _ (hF he)) hr h₂

theorem Readings.light (h : a.Readings T d r n) (hr : 0 < R) :
    (∑ e ∈ E, d e * ((T e).filter (fun t => a.depth t ≤ R^5)).card) ≤
      37*n*R^4+40*R^5*(a.tiles (R^5) n).card := by
  let J := a.tiles (R^5) n
  let B := (range n).filter (fun t => a.depth t ≤ R^5)
  let U := fun e => (T e).filter (fun t => a.depth t ≤ R^5)
  let f := a.label (R^5)
  have hc (A : Finset ℕ) (hs : A ⊆ range n) :
      ∑ c ∈ J, (A.filter fun t => f t = c).card = A.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem
      (fun t ht => a.mem_tiles (mem_range.mp (hs ht)).le _)]
  have hb : B ⊆ range n := filter_subset ..
  have hx : (∑ e ∈ E, d e * (U e).card) =
      ∑ c ∈ J, ∑ e ∈ E, d e * ((U e).filter fun t => f t = c).card := by
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    rw [←mul_sum,hc _ ((filter_subset ..).trans (h.sub e he))]
  change (∑ e ∈ E, d e * (U e).card) ≤ _
  rw [hx]
  have hy (c) (_ : c ∈ J) :
      (∑ e ∈ E, d e * ((U e).filter fun t => f t = c).card) ≤
        37*(B.filter (fun t => f t = c)).card*R^4+40*R^5 := by
    apply h.fit (U := fun e => (U e).filter (fun t => f t = c)) (c := c)
      (fun _ _ => (filter_subset ..).trans (filter_subset ..)) _ _ hr
    · intro t ht
      exact ⟨(mem_filter.mp (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩
    intro e he
    exact filter_subset_filter _ (filter_subset_filter _ (h.sub _ he))
  apply (sum_le_sum hy).trans
  rw [sum_add_distrib,←sum_mul,←mul_sum,hc _ hb,sum_const,smul_eq_mul,mul_comm J.card]
  have hh : B.card ≤ n := (card_le_card hb).trans (card_range n).le
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)) _

end Frame

end Sweep

end Directions
