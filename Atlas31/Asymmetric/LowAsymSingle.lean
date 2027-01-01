/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowAsym5
public import Critical31.Rational.CriticalAsymSingle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ}

theorem short_letter (hs : 3 ≤ C.s) (ht : 1 < C.T) (hd : ∀ i, C.d i=1) (i : ℤ) :
    C.Minus i ∨ C.Flat i ∨ C.Plus i := by
  obtain ⟨r,a,_,_,he,hh⟩ := C.triple_asymm hs ht i
  rw [C.M_of_d_eq_one (hd _),one_smul,neg_smul,add_comm (-(r • C.p i)),←sub_eq_add_neg] at he
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr he)

theorem short_flat (hs : 3 ≤ C.s) (ht : 1 < C.T) (hd : ∀ i, C.d i=1) :
    ∃ i : ℤ, C.Flat i := by
  have hp := zero_lt_one.trans ht
  by_contra! hn
  have hh (n : ℕ) : ∃ m : ℤ, C.delta n = C.T^m * C.delta 0 ∧ (m-n)%2 = 0 := by
    induction n with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨m,hm,he⟩ := ih
      rw [Nat.cast_succ]
      rcases C.short_letter hs ht hd n with h|h|h
      · refine ⟨m-1,?_,by omega⟩
        rw [Rec.delta_eq h,hm,zpow_sub₀ hp.ne',zpow_one,div_eq_inv_mul,mul_assoc]
      · exact (hn _ h).elim
      refine ⟨m+1,?_,by omega⟩
      rw [Rec.delta_eq h,hm,zpow_add₀ hp.ne',zpow_one]
      ring
  obtain ⟨m,hm,he⟩ := hh C.s
  have hf := C.delta_period 0
  rw [zero_add] at hf
  have ht' : C.T^m = 1 := by
    apply mul_right_cancel₀ (C.delta_pos 0).ne'
    rw [←hm,hf,one_mul]
  have := (zpow_eq_one_iff_right₀ hp.le ht.ne').mp ht'
  have := Nat.odd_iff.mp (C.odd ht)
  omega

theorem short_turn (hi : C.Flat i) : C.Flat (i+C.s) := by
  rw [Flat,Rec,show i+C.s+2=i+2+C.s by omega,show i+C.s+1=i+1+C.s by omega,
    C.turn,C.turn,C.turn,smul_neg,smul_neg,hi]
  abel

theorem triangle_parameters (hs : C.s=3) (ht : 1 < C.T) (hd : ∀ i, C.d i=1)
    (hi : C.Flat i) : C.T=2 ∨ C.T^2=C.T+1 := by
  have coef {a r : ℝ} (h : C.Rec (i+1) a r) : a=1 ∧ r=C.T-1 := by
    have h₁ := Rec.step h
    rw [show i+3=i+C.s by omega,C.turn] at h₁
    have h₂ : C.p (i+2) = (C.T-1) • C.p (i+1) - C.p i := by
      rwa [Flat,Rec,one_smul] at hi
    have hd₀ := C.adj_pos i
    have he := congrArg (fun w => det (C.p (i+1)) w) h₁
    have he' := congrArg (fun w => det (C.p i) w) h₁
    simp only [h₂,det_sub_right,det_smul_right,det_self,det_neg_right,det_swap (C.p i)] at he he'
    have hp : a=1 := by apply mul_right_cancel₀ hd₀.ne'; linarith
    rw [hp] at he'
    exact ⟨hp,by apply mul_right_cancel₀ hd₀.ne'; linarith⟩
  rcases C.short_letter hs.ge ht hd (i+1) with hh|hh|hh
  · right
    have he := (coef hh).2
    have hp := zero_lt_one.trans ht
    rw [inv_eq_one_div,div_eq_iff hp.ne'] at he
    linarith
  · exact Or.inl (by linarith [(coef hh).1])
  linarith [(coef hh).2]

theorem pentagon_parameters (hs : C.s=5) (ht : 1 < C.T) (hd : ∀ i, C.d i=1) :
    (C.T-1)^2 = (C.T-1)+1 := by
  have hr := C.asymmetric_five hs ht hd
  let a := C.T-1
  have hz : C.p 2 = a • C.p 1 - C.p 0 := hr 0
  have hw : C.p 3 = a • C.p 2 - C.p 1 := hr 1
  have hv : C.p 4 = a • C.p 3 - C.p 2 := hr 2
  have hu : C.p 5 = a • C.p 4 - C.p 3 := hr 3
  obtain ⟨h₁,h₂,_⟩ := constant_determinants hz hw hv hu
  have hp : 0 < det (C.p 0) (C.p 1) := C.adj_pos 0
  have hg : 0 < a^2-1 := pos_of_mul_pos_left (h₁ ▸ C.order 0 3 (by omega) (by omega)) hp.le
  rw [show (5:ℤ) = 0+C.s by omega,C.turn,det_neg_right,det_self,neg_zero] at h₂
  have ha : 0 < a := sub_pos.mpr ht
  have hh : a^2-a-1=0 := (mul_eq_zero.mp ((mul_eq_zero.mp h₂.symm).resolve_right hp.ne')).resolve_right
    (by linarith)
  change a^2=a+1
  linarith

end IndexedSpokes

end Directions.Critical
