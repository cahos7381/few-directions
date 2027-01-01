/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalSingleCoefficients

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The six symbolic and six rational windows force a constant recurrence. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}


namespace Coefficients

variable {f : ℤ → ℝ} (F : C.Coefficients f)
  (S : C.SymbolicWindows) (R : C.RationalWindows)
include F S R

theorem no_large_unit (h : 2 < f i) (hu : f (i+1) = 1) : False := by
  have hf : C.AA i (2+(f i-2)) 1 := ⟨by rw [add_sub_cancel];exact F.rel _,
    by simpa only [hu] using F.rel (i+1)⟩
  rcases S.row5 F.all_a _ _ (sub_pos.mpr h) hf with ht|ht
  · have hh : 2+(f i-2)=3 := by linarith
    rw [hh] at hf
    exact R.no_aa41 (R.aa31 _ hf)
  have hh : 2+(f i-2)=4 := by linarith
  rw [hh] at hf
  exact R.no_aa41 hf

variable (H : C.SingleContext)
include H

theorem large_stays (h : 2 < f i) (n : ℕ) : 2 < f (i+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc]
    rcases (F.one_le H (i+n+1)).eq_or_lt with hu|hu
    · exact (F.no_large_unit S R ih hu.symm).elim
    rwa [←(F.pair H (i+n)).2.equal_of_large (by linarith) hu]

theorem no_unit (i : ℤ) (hu : f (i+1) = 1) : False := by
  have h₁ : f i ≤ 2 := le_of_not_gt (fun h => F.no_large_unit S R h hu)
  have h₂ : f (i+2) ≤ 2 := by
    by_contra! hn
    have hs := C.two
    have hh := F.large_stays S R H hn (C.s-1)
    rw [show i+2+((C.s-1:ℕ):ℤ)=i+1+C.s by omega,F.period (i+1),hu] at hh
    linarith
  have ht := F.triple H i
  rw [hu,mul_one] at ht
  linarith [mul_le_mul_of_nonneg_right h₁ (F.pos (i+2)).le,
    mul_le_mul_of_nonneg_left h₂ (F.pos i).le]

theorem strict (i : ℤ) : 1 < f i := by
  apply lt_of_le_of_ne (F.one_le H i)
  intro he
  exact F.no_unit S R H (i-1) (by rw [sub_add_cancel,he])

theorem constant (i : ℤ) : f i = f 0 := by
  have e (j : ℤ) : f j = f (j+1) :=
    (F.pair H _).2.equal_of_large (F.strict S R H _) (F.strict S R H _)
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (e _).symm.trans ih
  | pred n ih =>
    rw [e (- (n:ℤ)-1),sub_add_cancel]
    exact ih

end Coefficients

theorem constant_of_windows (C : IndexedSpokes) (H : C.SingleContext)
    (S : C.SymbolicWindows) (R : C.RationalWindows) :
    ∃ a : ℝ, 0 < a ∧ ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i := by
  have ha := H.all_a S R
  let f (i : ℤ) := (ha i).choose
  have F : C.Coefficients f :=
    ⟨fun i => (ha i).choose_spec.1,fun i => (ha i).choose_spec.2⟩
  refine ⟨f 0,F.pos _,?_⟩
  intro i
  rw [F.rel i,F.constant S R H i,one_smul]

end IndexedSpokes

end Directions.Critical
