module

public import Addenda.Limits.TraceAxis

/-!
# Counting ordered chord decompositions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

def matchRatio (u v : ℂ) (l : ℝ) := (power u / power v) / l

def friends (A : Finset ℂ) (u v : ℂ) (s : ℂ × ℂ) :=
  group A u v (matchRatio u v (ratio u v s))

def pairs (A : Finset ℂ) (u v : ℂ) :=
  A.offDiag.sigma (α := fun _ => ℂ × ℂ) (friends A u v)

def exceptional (A : Finset ℂ) (u v : ℂ) :=
  A.offDiag.filter fun s => special u v (matchRatio u v (ratio u v s))

namespace Pair

variable (p : Pair O A u v)
include p

theorem dual (_hs : s ∈ A.offDiag) : matchRatio u v (matchRatio u v (ratio u v s)) = ratio u v s := by
  unfold matchRatio
  field_simp [power_ne p.first,power_ne p.second]

theorem exceptional_card : (exceptional A u v).card ≤ 2*A.card := by
  have hx : ∃ b : ℝ, ∀ l, special u v l → l = 1 ∨ l = b := by
    by_cases h : ∃ l : ℝ, u = l • v
    · obtain ⟨b,hb⟩ := h
      have hv : v ≠ 0 := by intro e;apply p.diff;rw [hb,e,smul_zero]
      refine ⟨b,fun l hl => ?_⟩
      rcases hl with h|h
      · exact Or.inl h
      exact Or.inr (smul_left_injective ℝ hv (h.symm.trans hb))
    exact ⟨1,fun l hl => Or.inl ((show l = 1 ∨ u = l • v from hl).resolve_right
      (fun he => h ⟨l,he⟩))⟩
  obtain ⟨b,hb⟩ := hx
  rw [two_mul]
  apply le_trans _ (Nat.add_le_add (p.group_card (matchRatio u v 1)) (p.group_card (matchRatio u v b)))
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro s hs
  obtain ⟨hs,h⟩ := mem_filter.mp hs
  have he := p.dual hs
  rcases hb _ h with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,by rw [h] at he;exact he.symm⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hs,by rw [h] at he;exact he.symm⟩)

theorem pairs_card (hh : 0 < h) (ha : A ⊆ roots h) :
    (pairs A u v).card ≤ 20*A.card^2 := by
  have hb (s) (hs : s ∈ A.offDiag) :
      (friends A u v s).card ≤ 18 + (if s ∈ exceptional A u v then A.card else 0) := by
    split_ifs with he
    · exact (p.group_card _).trans (Nat.le_add_left ..)
    exact (p.narrow hh ha (fun h => he (mem_filter.mpr ⟨hs,h⟩))).trans (Nat.le_add_right ..)
  have hs : (A.offDiag.filter (· ∈ exceptional A u v)) ⊆ exceptional A u v :=
    fun _ h => (mem_filter.mp h).2
  have hw := (card_le_card hs).trans p.exceptional_card
  rw [pairs,card_sigma]
  apply le_trans (sum_le_sum hb)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  have h₁ : A.offDiag.card ≤ A.card*A.card := by rw [offDiag_card];omega
  linarith only [Nat.mul_le_mul_right 18 h₁,Nat.mul_le_mul_right A.card hw]

end Pair

end Trace

end Directions
