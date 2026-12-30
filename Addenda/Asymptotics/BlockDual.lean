module

public import Addenda.Asymptotics.Escape28Cascade

/-!
# A scalar inequality for simultaneous power blocks

Block j has total L times its mass, seen energy against the full chord
and bridge energy against the union of higher blocks. The list is ordered
by increasing exponent. Zero layers allow gaps. The Bool is true when the
current exponent is in the less favored parity.
-/

@[expose] public section
noncomputable section
namespace Directions.BandGap.Escape28.Radial.Blocks

structure Layer where
  total : ℝ
  seen : ℝ
  bridge : ℝ

def debt : List Layer → ℝ
  | [] => 0
  | x::xs => x.total-x.seen+debt xs

def crossed : List Layer → ℝ
  | [] => 0
  | x::xs => x.bridge+crossed xs

def base : List Layer → ℝ
  | [] => 0
  | _::xs => debt xs+base xs

def fee : Bool → List Layer → ℝ
  | _, [] => 0
  | e, x::xs => (if e then x.total else 0)+fee (!e) xs

def payment : ℝ → ℝ → Bool → List Layer → ℝ
  | _, _, _, [] => 0
  | d, a, e, x::xs =>
    max 0 ((if e then a else 0)-d)*x.total+d*x.seen+payment (d-1) a (!e) xs

inductive Feasible (E : ℝ) : List Layer → Prop
  | nil : 0 ≤ E → Feasible E []
  | cons {x : Layer} {xs : List Layer} :
      0 ≤ x.seen → x.seen ≤ x.total → x.bridge ≤ x.seen → x.bridge ≤ 2*debt xs →
      crossed (x::xs) ≤ E+base (x::xs) →
      Feasible E xs → Feasible E (x::xs)

variable {a d E : ℝ} {xs : List Layer} {x : Layer}

theorem Feasible.debt_nonneg (h : Feasible E xs) : 0 ≤ debt xs := by
  induction h with
  | nil _ => exact le_rfl
  | cons _ h₁ _ _ _ _ ih => exact add_nonneg (sub_nonneg.mpr h₁) ih

theorem Feasible.signed (h : Feasible E xs) : crossed xs ≤ E+base xs := by
  cases h with
  | nil hh => simpa [crossed,base] using hh
  | cons _ _ _ _ hh _ => exact hh

theorem Feasible.parity (h : Feasible E xs) :
    crossed xs ≤ base xs + fee false xs ∧
    crossed xs ≤ base xs + fee true xs - debt xs := by
  induction h with
  | nil _ => simp [crossed,base,fee,debt]
  | cons _ _ hb hc _ _ ih =>
    simp only [crossed,base,fee,debt,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false]
    constructor
    · linarith only [hc,ih.2]
    · linarith only [hb,ih.1]

theorem Feasible.parity' (h : Feasible E xs) (e : Bool) :
    crossed xs ≤ base xs + fee e xs := by
  cases e
  · exact h.parity.1
  exact h.parity.2.trans (sub_le_self _ h.debt_nonneg)

theorem Feasible.weighted (h : Feasible E xs) (e : Bool) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    crossed xs ≤ (1-a)*E + base xs + a*fee e xs := by
  linarith only [mul_le_mul_of_nonneg_left h.signed (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_left (h.parity' e) ha]

theorem payment_linear (hd : d ≤ 0) (ha : 0 ≤ a) (e : Bool) (xs : List Layer) :
    payment d a e xs = base xs + a*fee e xs - d*debt xs := by
  induction xs generalizing d e with
  | nil => simp [payment,base,fee,debt]
  | cons x xs ih =>
    have hp : 0 ≤ (if e then a else 0)-d := by split <;> linarith
    rw [payment,max_eq_right hp,ih (by linarith),base,fee,debt]
    cases e <;> simp <;> ring

set_option maxHeartbeats 800000 in
theorem first_payment (h : Feasible E (x::xs)) (ht : Feasible E xs)
    (hb : x.bridge ≤ x.seen) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (e : Bool) :
    crossed (x::xs) ≤ (1-a)*E + payment d a e (x::xs) := by
  rw [payment,payment_linear (by linarith) ha]
  cases e
  · simp only [Bool.false_eq_true,ite_false,Bool.not_false,max_eq_left (sub_nonpos.mpr hd)]
    have h₀ := h.weighted false ha ha'
    have h₁ : crossed (x::xs) ≤ x.seen + ((1-a)*E + base xs + a*fee true xs) :=
      add_le_add hb (ht.weighted true ha ha')
    simp only [base,fee,Bool.false_eq_true,ite_false,Bool.not_false] at h₀
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hd'),
      mul_le_mul_of_nonneg_left h₁ hd]
  simp only [ite_true,Bool.not_true]
  have h₀ := h.signed
  have h₂ := h.parity.2
  simp only [base,fee,debt,ite_true,Bool.not_true] at h₀ h₂
  rcases le_total d a with hda | hda
  · rw [max_eq_right (sub_nonneg.mpr hda)]
    have hp := h.debt_nonneg
    rw [debt] at hp
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha'),
      mul_le_mul_of_nonneg_left h₂ ha,mul_nonneg (sub_nonneg.mpr hda) hp]
  rw [max_eq_left (sub_nonpos.mpr hda)]
  have h₁ : crossed (x::xs) ≤ x.seen + (E + base xs) := add_le_add hb ht.signed
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hd'),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hda),mul_le_mul_of_nonneg_left h₂ ha]

theorem Feasible.dual (h : Feasible E xs) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (e : Bool) :
    crossed xs ≤ (1-a)*E + payment d a e xs := by
  induction h generalizing d e with
  | nil he => simpa [crossed,payment] using mul_nonneg (sub_nonneg.mpr ha') he
  | @cons x xs hp hs hb hc hh ht ih =>
    rcases le_total d 1 with hd'|hd'
    · exact first_payment (.cons hp hs hb hc hh ht) ht hb hd hd' ha ha' e
    have h₀ : (if e then a else 0)-d ≤ 0 := by split <;> linarith
    rw [crossed,payment,max_eq_left h₀]
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hd') hp,ih (sub_nonneg.mpr hd') (!e)]

theorem Feasible.mono {F : ℝ} (h : Feasible E xs) (hef : E ≤ F) : Feasible F xs := by
  induction h with
  | nil h0 => exact .nil (h0.trans hef)
  | cons hp hs hb hc hh _ ih =>
    exact .cons hp hs hb hc (hh.trans (add_le_add_left hef _)) ih

end Directions.BandGap.Escape28.Radial.Blocks
