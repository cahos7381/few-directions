/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalAsymParity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The flat recurrence for five asymmetric singleton axes. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v T : ℝ}

/-- At five axes the propagation proof applies through offset four. -/
structure Asym5 (C : IndexedSpokes) : Prop where
  count : 5 ≤ C.s
  strict : 1 < C.T
  single : ∀ i : ℤ, C.d i = 1

namespace Asym5

variable (H : Asym5 C)
include H

theorem pos : 0 < C.T := zero_lt_one.trans H.strict

theorem letter (i : ℤ) : C.Minus i ∨ C.Flat i ∨ C.Plus i := by
  obtain ⟨r,a,_,_,he,hh⟩ := C.triple_asymm (by have := H.count;omega) H.strict i
  rw [C.M_of_d_eq_one (H.single _),one_smul,neg_smul,add_comm (-(r • C.p i)),←sub_eq_add_neg] at he
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr he)

theorem criterion (hx : C.p i = u • C.p (i+1) - v • C.p (i+2))
    (hw : C.Rec (i+1) c d) : v*d < u*c ∧ Five u v c d :=
  C.four_criterion (by have := H.count;omega) i (H.single _) (H.single _) (H.single _)
    (H.single _) hx hw.step

theorem flat_pair (h₁ : C.Flat i) (h₂ : C.Rec (i+1) c d) :
    1*d < (C.T-1)*c ∧ Five (C.T-1) 1 c d := by
  have he := Rec.reverse h₁ zero_lt_one
  rw [div_one,inv_one] at he
  exact H.criterion he h₂

theorem minus_pair (h₁ : C.Minus i) (h₂ : C.Rec (i+1) c d) :
    C.T*d < (C.T^2-1)*c ∧ Five (C.T^2-1) C.T c d := by
  have he := Rec.reverse h₁ (inv_pos.mpr H.pos)
  rw [inv_inv,show (C.T-C.T⁻¹)/C.T⁻¹=C.T^2-1 by
    rw [div_inv_eq_mul,sub_mul,inv_mul_cancel₀ H.pos.ne',sq]] at he
  exact H.criterion he h₂

theorem plus_pair (h₁ : C.Plus i) (h₂ : C.Rec (i+1) c d) :
    C.T⁻¹*d < (C.T-C.T⁻¹)*c ∧ Five (C.T-C.T⁻¹) C.T⁻¹ c d := by
  have he := Rec.reverse h₁ H.pos
  rw [show (C.T^2-1)/C.T=C.T-C.T⁻¹ by
    rw [div_eq_iff H.pos.ne',sub_mul,inv_mul_cancel₀ H.pos.ne',sq]] at he
  exact H.criterion he h₂

theorem flat_plus (h₁ : C.Flat i) (h₂ : C.Plus (i+1)) : C.T = 2 :=
  flat_plus_two H.strict (H.flat_pair h₁ h₂)

theorem minus_flat (h₁ : C.Minus i) (h₂ : C.Flat (i+1)) : C.T = 2 := by
  have hh := H.minus_pair h₁ h₂
  exact flat_plus_two H.strict ⟨by rw [mul_comm,mul_comm (C.T-1)];exact hh.1,hh.2.flip⟩

theorem flat_minus (h₁ : C.Flat i) (h₂ : C.Minus (i+1)) : 0 < C.T^2-C.T-1 :=
  large_of_flat_minus H.strict (H.flat_pair h₁ h₂).1

theorem minus_minus (h₁ : C.Minus i) (h₂ : C.Minus (i+1)) (hg : 0 < C.T^2-C.T-1) : False :=
  minus_minus_impossible H.strict hg (H.minus_pair h₁ h₂).2

theorem plus_plus (h₁ : C.Plus i) (h₂ : C.Plus (i+1)) (hg : 0 < C.T^2-C.T-1) : False :=
  minus_minus_impossible H.strict hg (H.plus_pair h₁ h₂).2.flip

theorem four_chords (i : ℤ) :
    code (C.T • C.p i + C.p (i+4)) ∈ C.D ∧ code (C.p i + C.T • C.p (i+4)) ∈ C.D := by
  have hs := H.count
  have hh := (C.evenDir i (i+4) (by omega) (by omega) (by rw [Int.even_iff];omega)
    _ (C.one _) _ (C.one _)).2
  simpa only [one_smul] using hh.symm

theorem zigzag (h₁ : C.Flat i) (h₂ : C.Minus (i+1)) (h₃ : C.Plus (i+2)) : C.T = 2 := by
  have ht := H.strict
  have hs := H.count
  have h₄ : C.p (i+4) = (C.T^2-1) • C.p (i+3) - C.T • C.p (i+2) := by
    rw [show i+4=i+2+2 by omega,show i+3=i+2+1 by omega]
    exact h₃
  obtain ⟨e₁,e₂,e₃,e₄⟩ := zigzag_equations H.pos h₁ (Rec.step h₂) h₄
  have hd := C.adj_pos i
  have hg := H.flat_minus h₁ h₂
  obtain ⟨hc,hd'⟩ := H.four_chords i
  rcases lt_trichotomy C.T 2 with hl|he|hu
  · have hn : C.T^2-2*C.T-1 < 0 := by nlinarith
    have hv : 0 < det (C.p (i+3)) (C.p i + C.T • C.p (i+4)) := by
      rw [det_swap,e₃]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hn hd)
    have hw : 0 < det (C.p i + C.T • C.p (i+4)) (C.p (i+4)) := by
      rw [det_add_left,det_smul_left,det_self,mul_zero,add_zero]
      exact C.order _ _ (by omega) (by omega)
    have hf := C.gap_single_det (i+3) (H.single _) (H.single _) hd' hv
      (by rw [show i+3+1=i+4 by omega];exact hw)
    rw [show i+3+1=i+4 by omega,e₄] at hf
    have ha := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero H.pos.ne') (sub_neg.mpr hl)
    have hb := mul_neg_of_neg_of_pos ha (add_pos H.pos zero_lt_one)
    exact ((mul_neg_of_neg_of_pos hb hd).ne hf).elim
  · exact he
  have hv : 0 < det (C.T • C.p i+C.p (i+4)) (C.p (i+2)) := by
    apply pos_of_mul_pos_right _ H.pos.le
    rw [e₂]
    exact mul_pos (mul_pos (sub_pos.mpr ht) hg) hd
  have hn := mul_pos (mul_pos (mul_pos H.pos (sub_pos.mpr hu)) (add_pos H.pos zero_lt_one)) hd
  have hw : det (C.T • C.p i+C.p (i+4)) (C.p (i+1)+C.p (i+2)) < 0 := by
    rw [e₁,neg_mul]
    exact neg_lt_zero.mpr hn
  have hx : 0 < det (C.p (i+1)) (C.T • C.p i+C.p (i+4)) := by
    rw [det_add_right] at hw
    rw [det_swap]
    linarith
  have hf := C.gap_single_det (i+1) (H.single _) (H.single _) hc hx
    (by rw [show i+1+1=i+2 by omega];exact hv)
  rw [show i+1+1=i+2 by omega] at hf
  exact (hw.ne hf).elim

theorem scale_two_test (ht : C.T = 2) (i : ℤ) :
    ¬ TwoTest (C.p i) (C.p (i+1)) (C.p (i+4)) := by
  have hs := H.count
  have hh := C.order i (i+4) (by omega) (by omega)
  rintro (he|⟨hl,hu⟩)
  · exact hh.ne' he
  have hw : code ((2:ℝ) • C.p (i+1) - C.p (i+4)) ∈ C.D := by
    have hx := (C.oddDir (i+1) (i+4) (by omega) (by omega) (by rw [Int.odd_iff];omega)
      _ (C.one _) _ (C.one _)).2.2
    rw [code_sub_swap]
    simpa only [ht,one_smul] using hx
  have hr : 0 < det ((2:ℝ) • C.p (i+1) - C.p (i+4)) (C.p (i+1)) := by
    rw [det_add_right,det_swap (C.p i)] at hu
    linarith
  exact hu.ne' (C.gap_single_det i (H.single _) (H.single _) hw hl hr)

theorem scale_two_boundary (ht : C.T = 2) (h₁ : C.Flat i)
    (h₂ : C.Minus (i+1) ∨ C.Plus (i+1)) : False := by
  have hg : 0 < C.T^2-C.T-1 := by norm_num [ht]
  apply H.scale_two_test ht i
  apply scale_two_calc (C.adj_pos i) ht h₁
  have hh := H.letter (i+2)
  rcases h₂ with hm|hp
  · refine Or.inl ⟨Rec.step hm,?_⟩
    rcases hh with h|h|h
    · exact (H.minus_minus hm (by rw [show i+1+1=i+2 by omega];exact h) hg).elim
    · exact Or.inl (Rec.step2 h)
    exact Or.inr (Rec.step2 h)
  refine Or.inr ⟨Rec.step hp,?_⟩
  rcases hh with h|h|h
  · exact Or.inr (Rec.step2 h)
  · exact Or.inl (Rec.step2 h)
  exact (H.plus_plus hp (by rw [show i+1+1=i+2 by omega];exact h) hg).elim

theorem flat_next (h₁ : C.Flat i) : C.Flat (i+1) := by
  rcases H.letter (i+1) with hm|h|hp
  · have he : C.T = 2 := by
      rcases H.letter (i+2) with h|h|h
      · exact (H.minus_minus hm (by rw [show i+1+1=i+2 by omega];exact h)
          (H.flat_minus h₁ hm)).elim
      · exact H.minus_flat hm (by rw [show i+1+1=i+2 by omega];exact h)
      exact H.zigzag h₁ hm h
    exact (H.scale_two_boundary he h₁ (Or.inl hm)).elim
  · exact h
  exact (H.scale_two_boundary (H.flat_plus h₁ hp) h₁ (Or.inr hp)).elim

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

end Asym5

theorem asymmetric_five (C : IndexedSpokes) (hs : C.s=5) (h : 1 < C.T)
    (hd : ∀ i, C.d i = 1) :
    ∀ i : ℤ, C.p (i+2) = (C.T-1) • C.p (i+1) - C.p i := by
  have H : Asym5 C := ⟨hs.ge,h,hd⟩
  obtain ⟨j,hj⟩ := H.has_flat
  have step : Function.Periodic C.p (10 : ℤ) := by
    intro i
    rw [show i+10=i+C.s+C.s by omega,C.turn,C.turn,neg_neg]
  intro i
  let n := ((i-j)%10).toNat
  have eq (u : ℤ) : C.p (j+(n:ℤ)+u) = C.p (i+u) := by
    have he := step.zsmul ((i-j)/10) (j+n+u)
    rw [zsmul_eq_mul,Int.cast_id,show j+(n:ℤ)+u+(i-j)/10*10=i+u by
      unfold n
      omega] at he
    exact he.symm
  have hr := H.recurrence hj n
  rw [eq 2, eq 1, show C.p (j+n) = C.p i by simpa using eq 0] at hr
  exact hr

end IndexedSpokes


end Directions.Critical
