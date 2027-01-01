/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexRecurrence

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.Plain

variable {C : IndexedSpokes} {q : ℝ} (U : C.Plain q)
include U

theorem third (i : ℤ) : C.p (i+3) =
    (-U.t (i+1)) • C.p i + (U.t i * U.t (i+1)-1) • C.p (i+1) := by
  have he := U.rule (i+1)
  rw [show i+1+2=i+3 by omega,show i+1+1=i+2 by omega,U.rule i] at he
  rw [he,smul_add,smul_neg,smul_smul,neg_smul,sub_smul,one_smul,mul_comm (U.t i)]
  abel

theorem third_pos (i : ℤ) : 1 < U.t i * U.t (i+1) := by
  have hh := U.large
  have he := C.order i (i+3) (by omega) (by omega)
  rw [U.third,det_add_right,det_smul_right,det_smul_right,det_self,mul_zero,zero_add] at he
  exact sub_pos.mp (pos_of_mul_pos_left he (C.adj_pos _).le)

theorem fourth_pos (i : ℤ) :
    0 < U.t (i+2)*(U.t i * U.t (i+1)-1) - U.t i := by
  have hh := U.large
  have he := C.order i (i+2+2) (by omega) (by omega)
  rw [U.rule,show i+2+1=i+3 by omega,U.rule i,U.third] at he
  simp only [det_add_right,det_smul_right,det_neg_right,det_self,mul_zero,neg_zero,zero_add] at he
  apply pos_of_mul_pos_left _ (C.adj_pos i).le
  linarith

theorem cross (i : ℤ) {u : ℝ} (hu : u ∈ C.A i) :
    code (u • C.p i + C.p (i+3)) ∈ C.D := by
  have hh := U.large
  simpa only [one_smul] using (C.oddDir i (i+3) (by omega) (by omega)
    (by exact ⟨1, by omega⟩) _ hu _ (C.one _)).1

theorem two (hq : q=2) : False := by
  have hc (j : ℤ) : U.t j = 1 ∨ U.t j = 2 := by
    have := U.options j
    rcases this with h|h <;> [left; right] <;> nlinarith
  obtain ⟨i,hi⟩ := U.below_two
  have he := (hc i).resolve_right hi.ne
  have h₁ := U.third_pos (i-1)
  rw [sub_add_cancel,he,mul_one] at h₁
  have h₂ := U.third_pos i
  rw [he,one_mul] at h₂
  have hf := U.fourth_pos (i-1)
  rw [sub_add_cancel,show i-1+2=i+1 by omega,he,
      (hc (i-1)).resolve_left h₁.ne',(hc (i+1)).resolve_left h₂.ne'] at hf
  norm_num at hf

theorem equal_coeff (hq : 2 < q) (i : ℤ) : U.t i = U.t (i+1) := by
  have hg (j : ℤ) : 1 < U.t j := by
    rcases U.options j with h|h <;> nlinarith
  have hh := U.cross i (C.one i)
  have hm : C.p i + C.p (i+3) =
      (U.t i-1) • C.p (i+1) + (U.t (i+1)-1) • C.p (i+1+1) := by
    have he := U.rule (i+1)
    rw [show i+1+2=i+3 by omega] at he
    rw [he,sub_smul,sub_smul,one_smul,one_smul,show i+1+1=i+2 by omega,U.rule i]
    abel
  rw [one_smul,hm] at hh
  have ht := mul_pos (show 0 < q-1 by linarith) (show 0 < q^2-2 by nlinarith)
  rcases U.gap_choices (i+1) (sub_pos.mpr (hg _)) (sub_pos.mpr (hg _)) hh with h|h|h
  · linarith
  · rcases U.options i with a|a <;> rcases U.options (i+1) with b|b <;>
      first | exact a.trans b.symm | rw [a,b] at h; linarith
  · rcases U.options i with a|a <;> rcases U.options (i+1) with b|b <;>
      first | exact a.trans b.symm | rw [a,b] at h; linarith

theorem impossible : False := by
  have hq := U.rate.lt_of_ne (fun h => U.two h.symm)
  obtain ⟨i,hi⟩ := U.below_two
  have ha : U.t i = q-1 := (U.options i).resolve_right (by intro he;nlinarith)
  have hb := (U.equal_coeff hq i).symm.trans ha
  have hc : U.t (i+2) = q-1 := by
    rw [show i+2=i+1+1 by omega,←U.equal_coeff hq (i+1),hb]
  have hg := U.fourth_pos i
  rw [ha,hb,hc] at hg
  have hd : 1 < (q-1)*(q-1)-1 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by linarith)
    linarith
  have he := U.cross i (u:=q) (by rw [U.endpoints];simp)
  have hx : q • C.p i + C.p (i+3) =
      (1:ℝ) • C.p i + ((q-1)*(q-1)-1) • C.p (i+1) := by
    rw [U.third,ha,hb,←add_assoc,←add_smul,show q + -(q-1) = 1 by ring]
  rw [hx] at he
  rcases U.gap_choices i zero_lt_one (zero_lt_one.trans hd) he with h|h|h
  · linarith
  · have := one_lt_mul_of_lt_of_le (show 1 < q by linarith) hd.le
    linarith
  · nlinarith

end IndexedSpokes.Plain

end Directions.Critical
