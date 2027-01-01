/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalAsymBoundary

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Parity of the determinant exponents forces a flat step. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v T : ℝ}

def delta (C : IndexedSpokes) (i : ℤ) := det (C.p i) (C.p (i+1))

theorem delta_pos (C : IndexedSpokes) (i : ℤ) : 0 < C.delta i := C.adj_pos i

theorem delta_period (C : IndexedSpokes) : Function.Periodic C.delta C.s := by
  intro i
  rw [delta,delta,show i+(C.s:ℤ)+1=i+1+C.s by omega,C.turn,C.turn,det_neg_left,det_neg_right,
    neg_neg]

theorem Rec.delta_eq (h : C.Rec i a r) : C.delta (i+1) = r*C.delta i := by
  unfold delta
  rw [show i+1+1=i+2 by omega]
  exact h.det_step

namespace Asym

variable (H : Asym C)
include H

theorem signed_power (hn : ∀ i : ℤ, ¬ C.Flat i) (n : ℕ) :
    ∃ m : ℤ, C.delta n = C.T^m * C.delta 0 ∧ (m-n)%2 = 0 := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih
    rw [Nat.cast_succ]
    rcases H.letter n with h|h|h
    · refine ⟨m-1,?_,by omega⟩
      rw [Rec.delta_eq h,hm,zpow_sub₀ H.pos.ne',zpow_one,div_eq_inv_mul,mul_assoc]
    · exact (hn _ h).elim
    refine ⟨m+1,?_,by omega⟩
    rw [Rec.delta_eq h,hm,zpow_add₀ H.pos.ne',zpow_one]
    ring

theorem has_flat : ∃ i : ℤ, C.Flat i := by
  by_contra! hn
  obtain ⟨m,hm,he⟩ := H.signed_power hn C.s
  have hh := C.delta_period 0
  rw [zero_add] at hh
  have ht : C.T^m = 1 := by
    apply mul_right_cancel₀ (C.delta_pos 0).ne'
    rw [←hm,hh,one_mul]
  have := (zpow_eq_one_iff_right₀ H.pos.le H.strict.ne').mp ht
  have := Nat.odd_iff.mp (C.odd H.strict)
  omega

theorem propagate (h : C.Flat i) (n : ℕ) : C.Flat (i+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc]
    exact H.flat_next ih

theorem recurrence (h : C.Flat i) (n : ℕ) :
    C.p (i+(n:ℤ)+2) = (C.T-1) • C.p (i+n+1) - C.p (i+n) := by
  have hh := H.propagate h n
  rwa [Flat,Rec,one_smul] at hh

end Asym

end IndexedSpokes

end Directions.Critical
