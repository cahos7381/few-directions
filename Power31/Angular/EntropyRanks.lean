/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.EntropyForest

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {M k w i u a n b : ℕ} {t : ℕ → ℕ}

theorem bar_sub (h : a+n ≤ M) : bar a n ⊆ range M :=
  fun _ hi => mem_range.mpr ((mem_bar.mp hi).2.trans_le h)

/-- An increasing list of true direction ordinals. Missing labels are
included in the variations, and repeated ones contribute zero. -/
def gap (t : ℕ → ℕ) (i : ℕ) := t (i+1) - t i

def span (t : ℕ → ℕ) (a n : ℕ) := t (a+n-1) - t a + 1

theorem span_pos (t : ℕ → ℕ) (a n : ℕ) : 0 < span t a n := Nat.succ_pos _

theorem span_range (ht : Monotone t) (hi : i ∈ bar a n) :
    t i ∈ bar (t a) (span t a n) := by
  obtain ⟨h₁,h₂⟩ := mem_bar.mp hi
  have := ht (show i ≤ a+n-1 by omega)
  rw [mem_bar,span]
  exact ⟨ht h₁,by omega⟩

theorem gap_sum (ht : Monotone t) (a n : ℕ) :
    ∑ i ∈ bar a n, gap t i = t (a+n) - t a := by
  induction n with
  | zero => simp [bar]
  | succ n ih =>
    have hi : bar (a+n) 1 = {a+n} := by ext; simp only [mem_bar,mem_singleton]; omega
    rw [bar_join,sum_union (bar_disjoint ..),hi,sum_singleton,ih,gap,←Nat.add_assoc a n 1]
    have := ht (Nat.le_add_right a n)
    have := ht (Nat.le_add_right (a+n) 1)
    omega

theorem span_le_gap (ht : Monotone t) (a n : ℕ) :
    (span t a n : ℝ) ≤ 1 + ∑ i ∈ bar a n, (gap t i : ℝ) := by
  have : span t a n ≤ 1 + ∑ i ∈ bar a n, gap t i := by
    rw [gap_sum ht,span]
    have := ht (Nat.sub_le (a+n) 1)
    omega
  exact_mod_cast this

theorem reverse_slots (M k u : ℕ) (hw : 0 < w) :
    ((slots M k w).filter fun i => u ∈ bar (i*w) (k*w)).card ≤ k := by
  have hsub : ((slots M k w).filter fun i => u ∈ bar (i*w) (k*w)).image
      (fun i => u/w-i) ⊆ range k := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h₁,h₂⟩ := mem_bar.mp (mem_filter.mp hi).2
    rw [←Nat.add_mul,←Nat.div_lt_iff_lt_mul hw] at h₂
    rw [←Nat.le_div_iff_mul_le hw] at h₁
    rw [mem_range]
    omega
  have hinj : Set.InjOn (fun i => u/w-i)
      ↑((slots M k w).filter fun i => u ∈ bar (i*w) (k*w)) := by
    intro i hi j hj h
    dsimp at h
    have h₁ := (Nat.le_div_iff_mul_le hw).mpr (mem_bar.mp (mem_filter.mp hi).2).1
    have h₂ := (Nat.le_div_iff_mul_le hw).mpr (mem_bar.mp (mem_filter.mp hj).2).1
    omega
  simpa only [card_range,card_image_iff.mpr hinj] using card_le_card hsub

theorem cover_sum {α : Type*} (F : Finset α) (S : α → Finset ℕ)
    (hsub : ∀ i ∈ F, S i ⊆ range M)
    (hcov : ∀ u ∈ range M, (F.filter fun i => u ∈ S i).card ≤ k)
    (g : ℕ → ℝ) (hg : ∀ u ∈ range M, 0 ≤ g u) :
    (∑ i ∈ F, ∑ u ∈ S i, g u) ≤ k * ∑ u ∈ range M, g u := by
  have h : ∀ i ∈ F, S i = (range M).filter fun u => u ∈ S i :=
    fun i hi => by ext u; rw [mem_filter]; exact ⟨fun hu => ⟨hsub i hi hu,hu⟩,And.right⟩
  calc
    _ = ∑ i ∈ F, ∑ u ∈ range M, if u ∈ S i then g u else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter,←h i hi]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro u hu
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcov u hu)) (hg u hu)

theorem deck_sum (M k : ℕ) (hw : 0 < w) (g : ℕ → ℝ) (hg : ∀ i ∈ range M, 0 ≤ g i) :
    deck M k w (fun a n => ∑ i ∈ bar a n, g i) ≤ k * ∑ i ∈ range M, g i :=
  cover_sum (slots M k w) (fun i => bar (i*w) (k*w))
    (fun _ hi => bar_sub (slots_valid hi)) (fun u _ => reverse_slots M k u hw) g hg

end Directions.BandGap.Lift.Polar
