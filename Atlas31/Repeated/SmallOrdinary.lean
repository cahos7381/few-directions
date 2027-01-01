/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallCycle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.SmallRate

variable {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q)
include L

theorem ordinary_width (hφ : q^2 ≠ q+1) (i : ℤ) : C.d i=2 :=
  ((L.layer i).card_bound L.symm).2 hφ

variable (hφ : q^2 ≠ q+1) (hσ : q^2 ≠ 2*q+1)
include hφ hσ

theorem ordinary_r (i : ℤ) : L.r i = 1 := (L.layer i).regular L.symm hφ hσ

theorem ordinary_t (i : ℤ) : L.t i = q-1 ∨ L.t i = q*(q-1) := by
  obtain ⟨j,hj,he⟩ := (L.layer i).equal_param L.symm (L.ordinary_r hφ hσ i)
  change L.a i*q^j=q-1 at he
  rw [t,L.maximum,L.ordinary_width hφ,show (2:ℕ)-1=1 by decide,pow_one]
  interval_cases j
  · rw [pow_zero,mul_one] at he
    exact Or.inr (by rw [he,mul_comm])
  rw [pow_one] at he
  exact Or.inl he

theorem ordinary_low : 2 ≤ q := by
  by_contra! hl
  have he := (L.layer 0).equal_small L.symm (L.ordinary_r hφ hσ 0) hl
  apply hφ
  apply he.2
  · exact (L.ordinary_width hφ _).le
  change (C.B (0+1)).card ≤ 2
  rw [C.B_card]
  exact (L.ordinary_width hφ _).le

theorem ordinary_rule (i : ℤ) : C.p (i+2) = -C.p i + L.t i • C.p (i+1) := by
  rw [L.recurrence,L.ordinary_r hφ hσ,neg_smul,one_smul]

theorem ordinary_product (hs : C.s = 4) (i : ℤ) : L.t i * L.t (i+1) = 2 := by
  have h : C.p (i+1+2) = -C.p (i-1) := by
    rw [show i+1+2=i-1+C.s by omega,C.turn]
  have hh := congrArg (det (C.p i)) h
  rw [L.ordinary_rule hφ hσ,show i+1+1=i+2 by omega,L.ordinary_rule hφ hσ i,
    show i+1=i-1+2 by omega,L.ordinary_rule hφ hσ (i-1),sub_add_cancel] at hh
  simp only [det_add_right,det_neg_right,det_smul_right,det_self] at hh
  rw [show i-1+2=i+1 by omega] at hh
  have he : det (C.p i) (C.p (i-1)) ≠ 0 := by
    rw [det_swap]
    exact neg_ne_zero.mpr (C.order _ _ (by omega : i-1 < i) (by omega)).ne'
  apply mul_right_cancel₀ he
  linarith

theorem ordinary_pair (hs : C.s = 4) (i : ℤ) :
    q=2 ∧ (L.t i=1 ∧ L.t (i+1)=2 ∨ L.t i=2 ∧ L.t (i+1)=1) := by
  have h := L.ordinary_product hφ hσ hs i
  have hq := L.ordinary_low hφ hσ
  have hm : 1 ≤ (q-1)^2 := by nlinarith
  have ht : 2 ≤ q*(q-1) := by nlinarith
  rcases L.ordinary_t hφ hσ i with hu|hu <;>
    rcases L.ordinary_t hφ hσ (i+1) with hv|hv <;> rw [hu,hv] at h
  · exact (hσ (by linarith)).elim
  · have he : q = 2 := by nlinarith [mul_le_mul_of_nonneg_left hm L.pos.le]
    exact ⟨he,Or.inl ⟨by linarith,by rw [hv,he];norm_num⟩⟩
  · have he : q = 2 := by nlinarith [mul_le_mul_of_nonneg_left hm L.pos.le]
    exact ⟨he,Or.inr ⟨by rw [hu,he];norm_num,by linarith⟩⟩
  nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) ht]

theorem ordinary_forms : q=2 ∧ (C.TripleForm 2 2 1 1 ∨ C.QuadForm 1 2) := by
  have hs : C.s ≤ 4 := by
    by_contra! hh
    obtain ⟨U⟩ := C.plain_of_rate hh L.symm L.many L.powers hφ hσ
    exact U.impossible
  have hd := L.ordinary_width hφ
  rcases (show C.s = 3 ∨ C.s = 4 by have := L.size;omega) with h|h
  · have hr := L.ordinary_r hφ hσ
    have ht := L.triple_anchor h 0 (hr _)
    refine ⟨?_,Or.inl (L.triple_intro h 0 (hd _) (hd _) (hd _) (hr _) ht)⟩
    have hq := L.ordinary_low hφ hσ
    rcases L.ordinary_t hφ hσ 0 with hu|hu
    · linarith
    nlinarith
  obtain ⟨hq,hp⟩ := L.ordinary_pair hφ hσ h 0
  refine ⟨hq,Or.inr ⟨h,hd,?_⟩⟩
  obtain ⟨i,ha,hb⟩ : ∃ i : ℤ, L.t i=1 ∧ L.t (i+1)=2 := by
    rcases hp with hh|⟨_,hh⟩
    · exact ⟨0,hh⟩
    rcases (L.ordinary_pair hφ hσ h (0+1)).2 with hk|hk
    · exact ⟨_,hk⟩
    linarith [hk.1]
  exact ⟨i,by rw [L.ordinary_rule hφ hσ i,ha],
    by rw [show i+3=i+1+2 by omega,L.ordinary_rule hφ hσ (i+1),hb,show i+1+1=i+2 by omega]⟩

end IndexedSpokes.SmallRate

end Directions.Critical
