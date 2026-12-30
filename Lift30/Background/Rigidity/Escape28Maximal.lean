module

public import Lift30.Background.Rigidity.Escape28Local

/-!
# Removing exceptionally fast rank windows

On a bounded slope interval, the total length budgets all rank scales at
once, with no a priori upper bound on an individual rescaled gap.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {f : ℕ → ℝ} {C a b n : ℕ}

def FastLeft (f : ℕ → ℝ) (C a i : ℕ) : Prop :=
  ∃ j, a ≤ j ∧ j < i ∧ C*((i:ℝ)-j) < f i-f j

def FastRight (f : ℕ → ℝ) (C b i : ℕ) : Prop :=
  ∃ j, i < j ∧ j ≤ b ∧ C*((j:ℝ)-i) < f j-f i

def exceptional (f : ℕ → ℝ) (C a b : ℕ) :=
  ((Icc a b).filter (FastLeft f C a)) ∪ ((Icc a b).filter (FastRight f C b))

theorem fast_left (hn : b-a ≤ n) (hab : a ≤ b)
    (hm : ∀ i j, a ≤ i → i ≤ j → j ≤ b → f i ≤ f j) :
    (C:ℝ)*((Icc a b).filter (FastLeft f C a)).card ≤ f b-f a := by
  induction n generalizing b with
  | zero =>
    have he : b = a := by omega
    subst b
    have hx : ¬ FastLeft f C a a := fun ⟨_,h,h',_⟩ => h'.not_ge h
    simp [filter_singleton,hx]
  | succ n ih =>
    by_cases hp : FastLeft f C a b
    · obtain ⟨j,hj,hj',hf⟩ := hp
      have hs : ((Icc a b).filter (FastLeft f C a)) ⊆
          ((Icc a j).filter (FastLeft f C a)) ∪ Ioc j b := by
        intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
        rcases le_or_gt i j with hg|hg
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,hg⟩,he⟩)
        exact mem_union_right _ (mem_Ioc.mpr ⟨hg,h₂⟩)
      have hc := (card_le_card hs).trans (card_union_le ..)
      rw [Nat.card_Ioc] at hc
      have hv := Nat.cast_le (α:=ℝ) |>.mpr hc
      rw [Nat.cast_add,Nat.cast_sub hj'.le] at hv
      have h := ih (b:=j) (by omega) hj (fun i k x y z => hm _ _ x y (by omega))
      linarith only [h,hf,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) C)]
    rcases hab.eq_or_lt with rfl|hu
    · simp [filter_singleton,hp]
    have hs : ((Icc a b).filter (FastLeft f C a)) ⊆
        ((Icc a (b-1)).filter (FastLeft f C a)) := by
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have h₃ : i ≠ b := fun h => hp (h ▸ he)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,he⟩
    have h := ih (b:=b-1) (by omega) (by omega) (fun i k x y z => hm _ _ x y (by omega))
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _)).trans
    exact h.trans (sub_le_sub_right (hm (b-1) b (by omega) (by omega) le_rfl) _)

theorem fast_right (hn : b-a ≤ n) (hab : a ≤ b)
    (hm : ∀ i j, a ≤ i → i ≤ j → j ≤ b → f i ≤ f j) :
    (C:ℝ)*((Icc a b).filter (FastRight f C b)).card ≤ f b-f a := by
  induction n generalizing a with
  | zero =>
    have he : b = a := by omega
    subst b
    have hx : ¬ FastRight f C a a := fun ⟨_,h,h',_⟩ => h.not_ge h'
    simp [filter_singleton,hx]
  | succ n ih =>
    by_cases hp : FastRight f C b a
    · obtain ⟨j,hj,hj',hf⟩ := hp
      have hs : ((Icc a b).filter (FastRight f C b)) ⊆
          ((Icc j b).filter (FastRight f C b)) ∪ Ico a j := by
        intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
        rcases le_or_gt j i with hg|hg
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hg,h₂⟩,he⟩)
        exact mem_union_right _ (mem_Ico.mpr ⟨h₁,hg⟩)
      have hc := (card_le_card hs).trans (card_union_le ..)
      rw [Nat.card_Ico] at hc
      have hv := Nat.cast_le (α:=ℝ) |>.mpr hc
      rw [Nat.cast_add,Nat.cast_sub hj.le] at hv
      have h := ih (a:=j) (by omega) hj' (fun i k x y z => hm _ _ (by omega) y z)
      linarith only [h,hf,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) C)]
    rcases hab.eq_or_lt with rfl|hu
    · simp [filter_singleton,hp]
    have hs : ((Icc a b).filter (FastRight f C b)) ⊆
        ((Icc (a+1) b).filter (FastRight f C b)) := by
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have h₃ : i ≠ a := fun h => hp (h ▸ he)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h₂⟩,he⟩
    have h := ih (a:=a+1) (by omega) (by omega) (fun i k x y z => hm _ _ (by omega) y z)
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _)).trans
    exact h.trans (sub_le_sub_left (hm a (a+1) le_rfl (by omega) (by omega)) _)

theorem maximal (hab : a ≤ b)
    (hm : ∀ i j, a ≤ i → i ≤ j → j ≤ b → f i ≤ f j) (C : ℕ) :
    (C:ℝ)*(exceptional f C a b).card ≤ 2*(f b-f a) := by
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_union_le ..)) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_add,mul_add,two_mul]
  exact add_le_add (fast_left le_rfl hab hm) (fast_right le_rfl hab hm)

end Directions.BandGap.Escape28.Clock
