/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalSingleBlocks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The coefficient bounds in a recurrent word of unit determinant steps. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}


theorem Five.equal_of_large (h : Five a 1 b 1) (ha : 1 < a) (hb : 1 < b) : a = b := by
  have hh := lt_mul_of_one_lt_left (zero_lt_one.trans hb) ha
  rcases h with h|h|h|h|h <;> linarith

theorem Five.small_second (h : Five a 1 b 1) (hab : 1 < a*b) (ha : 0 < a) (hb : b < 1) :
    (a+1)*b = 2 := by
  have hh := mul_lt_of_lt_one_right ha hb
  rcases h with h|h|h|h|h <;> linarith

structure Coefficients (C : IndexedSpokes) (f : ℤ → ℝ) : Prop where
  pos : ∀ i, 0 < f i
  rel : ∀ i, C.Rec i (f i) 1

namespace Coefficients

variable {f : ℤ → ℝ} (F : C.Coefficients f)
include F

theorem all_a : C.AllA := fun i => ⟨f i,F.pos _,F.rel _⟩

theorem period : Function.Periodic f C.s := by
  intro i
  have h := F.rel (i+C.s)
  rw [Rec,show i+(C.s:ℤ)+2=i+2+C.s by omega,show i+(C.s:ℤ)+1=i+1+C.s by omega,
    C.turn,C.turn,C.turn,smul_neg,smul_neg,neg_sub_neg,←neg_sub,neg_inj] at h
  exact (smul_left_inj (C.ne _)).mp (sub_left_inj.mp (h.symm.trans (F.rel _)))

variable (H : C.SingleContext)
include H

theorem pair (i : ℤ) : 1 < f i * f (i+1) ∧ Five (f i) 1 (f (i+1)) 1 :=
  H.a_pair (F.rel _) (F.rel _)

theorem triple (i : ℤ) : 0 < f i * f (i+1) * f (i+2) - f i - f (i+2) := by
  have hs := H.count
  have hh := C.order i (i+4) (by omega) (by omega)
  rw [(F.rel (i+2)).step2,(F.rel (i+1)).step,F.rel i] at hh
  simp only [det_sub_right,det_smul_right,det_self] at hh
  apply pos_of_mul_pos_left _ (C.adj_pos i).le
  linarith only [hh]

theorem lower (i : ℤ) : 1 ≤ f (i+1) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := F.pair H i
  obtain ⟨h₃,h₄⟩ := F.pair H (i+1)
  rw [show i+1+1=i+2 by omega] at h₃ h₄
  have ha := h₂.small_second h₁ (F.pos _) h
  have hc := h₄.flip.small_second (by rwa [mul_comm]) (F.pos _) h
  have he : f (i+2) = f i := by
    apply mul_right_cancel₀ (F.pos (i+1)).ne'
    linarith
  have ht := F.triple H i
  rw [he] at ht
  linarith [congrArg (· * f i) ha]

theorem one_le (i : ℤ) : 1 ≤ f i := by
  simpa only [sub_add_cancel] using F.lower H (i-1)

end Coefficients

end IndexedSpokes

end Directions.Critical
