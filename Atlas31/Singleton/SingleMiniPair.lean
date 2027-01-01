/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniInput
public import Critical31.Rational.CriticalSingleCoefficients
public import Critical31.Rational.CriticalWindows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}

/-- Geometric hypotheses in the range covered by the closed-window table. -/
structure MiniContext (C : IndexedSpokes) : Prop where
  low : 4 ≤ C.s
  high : C.s ≤ 8
  symm : C.T = 1
  single : ∀ i : ℤ, C.d i = 1
  no_four : ∀ i : ℤ, ¬(Directions.turn (C.p i) (C.p (i+1)) (C.p (i+2)) = 0 ∧
    Directions.turn (C.p (i+1)) (C.p (i+2)) (C.p (i+3)) = 0)
  nonrow : ∀ l : ℤ, ¬Tricolumnar (miniShape C.s (C.window l))

theorem short_letter_symm (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hd : ∀ i, C.d i=1) (i : ℤ) :
    (∃ a : ℝ, 0 < a ∧ C.Rec i a 1) ∨
    (∃ d : ℝ, 0 < d ∧ d < 1 ∧ C.Rec i (1-d) d) ∨
    ∃ d : ℝ, 1 < d ∧ C.Rec i (d-1) d := by
  obtain ⟨r,a,hr,ha,he,hh⟩ := C.triple_symm hs ht i
  rw [C.M_of_d_eq_one (hd _),one_smul,neg_smul,add_comm (-(r • C.p i)),←sub_eq_add_neg] at he
  rcases lt_trichotomy r 1 with h|h|h
  · have hu := hh.resolve_left h.ne
    rw [abs_of_neg (sub_neg.mpr h),neg_sub] at hu
    rw [hu] at he
    exact Or.inr (Or.inl ⟨r,hr,h,he⟩)
  · rw [h] at he
    exact Or.inl ⟨a,ha,he⟩
  have hu := hh.resolve_left h.ne'
  rw [abs_of_pos (sub_pos.mpr h)] at hu
  rw [hu] at he
  exact Or.inr (Or.inr ⟨r,h,he⟩)

theorem all_a_if_no_b (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hd : ∀ i, C.d i=1) (hb : ∀ i : ℤ, ∀ d : ℝ, 0 < d → d < 1 → ¬ C.Rec i (1-d) d) : C.AllA := by
  have h₁ (i : ℤ) : (∃ a : ℝ, 0 < a ∧ C.Rec i a 1) ∨ C.delta i < C.delta (i+1) := by
    rcases C.short_letter_symm hs ht hd i with ha|⟨d,hd,hu,hb'⟩|⟨d,hd,hc⟩
    · exact Or.inl ha
    · exact (hb i d hd hu hb').elim
    right
    rw [hc.delta_eq]
    exact lt_mul_of_one_lt_left (C.delta_pos _) hd
  have h₂ (i : ℤ) : C.delta i ≤ C.delta (i+1) := by
    rcases h₁ i with ⟨_,_,h⟩|h
    · rw [h.delta_eq,one_mul]
    exact h.le
  have h₃ (i : ℤ) (n : ℕ) : C.delta i ≤ C.delta (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      exact ih.trans (h₂ _)
  intro i
  apply (h₁ i).resolve_right
  have hh := h₃ (i+1) (C.s-1)
  rw [show i+1+((C.s-1:ℕ):ℤ)=i+C.s by omega,C.delta_period i] at hh
  exact hh.not_gt

theorem has_b_if_not_all_a (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hd : ∀ i, C.d i=1) (ha : ¬ C.AllA) :
    ∃ i : ℤ, ∃ d : ℝ, 0 < d ∧ d < 1 ∧ C.Rec i (1-d) d := by
  by_contra! hb
  exact ha (C.all_a_if_no_b hs ht hd hb)

namespace MiniContext

variable (H : C.MiniContext)
include H

theorem criterion (hx : C.p i = u • C.p (i+1) - v • C.p (i+2))
    (hw : C.Rec (i+1) c d) : v*d < u*c ∧ Five u v c d :=
  C.four_criterion (by have := H.low;omega) i (H.single _) (H.single _) (H.single _)
    (H.single _) hx hw.step

theorem a_pair (h₁ : C.Rec i a 1) (h₂ : C.Rec (i+1) b 1) :
    1 < a*b ∧ Five a 1 b 1 := by
  have he := h₁.reverse zero_lt_one
  rw [div_one,inv_one] at he
  simpa only [one_mul] using H.criterion he h₂

theorem b_pair (hk : 1 < k) (h₁ : C.Rec i (1-1/k) (1/k)) (h₂ : C.Rec (i+1) c d) :
    k*d < (k-1)*c ∧ Five (k-1) k c d := by
  have hp := zero_lt_one.trans hk
  have he := h₁.reverse (one_div_pos.mpr hp)
  rw [show (1-1/k)/(1/k) = k-1 by field_simp,one_div,inv_inv] at he
  exact H.criterion he h₂

theorem b_next (hk : 1 < k) (h₁ : C.Rec i (1-1/k) (1/k)) :
    ∃ c : ℝ, 0 < c ∧ C.BA i k c := by
  rcases C.short_letter_symm (by have := H.low;omega) H.symm H.single (i+1) with ⟨c,hc,h₂⟩|⟨d,hd,_,h₂⟩|⟨d,hd,h₂⟩
  · exact ⟨c,hc,h₁,h₂⟩
  · obtain ⟨hu,hv⟩ := H.b_pair hk h₁ h₂
    have hh := lt_mul_of_one_lt_left hd hk
    rcases hv with he|he|he|he|he <;> linarith
  have hu := (H.b_pair hk h₁ h₂).1
  linarith

end MiniContext

end IndexedSpokes

end Directions.Critical
