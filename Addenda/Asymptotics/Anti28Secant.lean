module

public import Addenda.Asymptotics.Anti28Extend

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


variable {r : ℕ} {p q z : V} {A B F : V → ℝ}

/-- A line containing three distinct source points has zero value at
each of the three. This is only applied to auxiliary points; the original
finite set does not need to contain a collinear triple. -/
theorem triple (ha : Pencil p r A) (hb : Pencil z r B) (hf : Pencil q r F)
    (hpz : A z = -(-1:ℝ)^r * B p) (hpq : A q = -(-1:ℝ)^r * F p)
    (hzq : B q = -(-1:ℝ)^r * F z) {a b : ℝ} (hne : a ≠ 0)
    (he : q = a • p + b • z) : F p = 0 := by
  have hA : A q = b^r * A z := by
    rw [he,add_comm,ha.shift,ha.form.homogeneous]
  have hB : B q = a^r * B p := by
    rw [he,hb.shift,hb.form.homogeneous]
  have hF : b^r * F z = (-1:ℝ)^r * a^r * F p := by
    have hm : b • z = ((-1:ℝ)*a) • p + (1:ℝ) • q := by
      rw [he,one_smul,neg_one_mul,neg_smul,←add_assoc,neg_add_cancel,zero_add]
    rw [← hf.form.homogeneous,hm,hf.shift,hf.form.homogeneous,mul_pow]
  have h₁ : F p = b^r * B p := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)))
    rw [← hpq,hA,hpz,mul_left_comm]
  have h₂ : a^r * F p = -(a^r * F p) := by
    calc
      _ = b^r * B q := by rw [hB,h₁,mul_left_comm]
      _ = -(-1:ℝ)^r * (b^r * F z) := by rw [hzq,mul_left_comm]
      _ = -(-1:ℝ)^r * ((-1:ℝ)^r * (a^r * F p)) := by rw [hF,mul_assoc]
      _ = -(a^r * F p) := by
        rw [← mul_assoc,neg_mul,← mul_pow,neg_mul_neg,one_mul,one_pow,neg_one_mul]
  have hz : (2:ℝ) * (a^r * F p) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h₂
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).resolve_left
    (pow_ne_zero r hne)

namespace Param

def Outside (q : V) : Prop := q 0 * q 2 ≠ q 1 * q 1

def offset (q : V) (s : ℝ) := q 1 - s*q 0

def polar (q : V) (s : ℝ) := q 2 - s*q 1 - s * (q 1 - s*q 0)

theorem offset_poly (q : V) : Poly 1 (offset q) :=
  (Poly.const 1 (q 1)).sub (Poly.id.mul_const (q 0))

theorem polar_poly (q : V) : Poly 2 (polar q) :=
  (((Poly.const 1 (q 2)).sub (Poly.id.mul_const (q 1))).mono (by decide)).sub
    (Poly.id.mul (offset_poly q))

theorem Outside.offset_ne (h : Outside q) : ∃ s, offset q s ≠ 0 := by
  by_contra! hh
  have hz : q 1 = 0 := by simpa [offset] using hh 0
  have hz' : q 0 = 0 := by simpa [offset,hz] using hh 1
  exact h (by simp [hz,hz'])

theorem Outside.polar_ne (h : Outside q) : ∃ s, polar q s ≠ 0 := by
  by_contra! hh
  have hz : q 2 = 0 := by simpa [polar] using hh 0
  have he : (2:ℝ) * (2 * q 1) = 0 := by
    calc
      _ = polar q (-1) - polar q 1 := by unfold polar; ring
      _ = 0 := by rw [hh,hh,sub_self]
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left two_ne_zero)).resolve_left
    two_ne_zero
  exact h (by simp [hz,hb])

theorem Outside.secant (h : Outside q) (s : ℝ)
    (hs : offset q s ≠ 0) (hd : polar q s ≠ 0) :
    ∃ (t a b : ℝ), a ≠ 0 ∧ q = a • point s + b • point t := by
  let t := (q 2-s*q 1)/offset q s
  have ht : t * (q 1-s*q 0) = q 2-s*q 1 :=
    div_mul_cancel₀ _ hs
  have hu : t-s ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz] at ht
    exact hd (sub_eq_zero.mpr ht.symm)
  let b := offset q s / (t-s)
  have hb : b * (t-s) = q 1-s*q 0 := div_mul_cancel₀ _ hu
  have he : q = (q 0-b) • point s + b • point t := by
    funext i
    fin_cases i
    · simp [point]
    · change q 1 = (q 0-b)*s+b*t
      calc
        _ = b * (t-s) + s * q 0 := by rw [hb]; ring
        _ = _ := by ring
    · change q 2 = (q 0-b)*(s*s)+b*(t*t)
      calc
        _ = t * (q 1-s*q 0) + s * q 1 := by rw [ht]; ring
        _ = (t+s) * (q 1-s*q 0) + s*s*q 0 := by ring
        _ = _ := by rw [← hb]; ring
  refine ⟨t,q 0-b,b,?_,he⟩
  intro hz
  rw [hz,zero_smul,zero_add] at he
  apply h
  rw [he]
  simp [point]
  ring

variable {S : Finset ℝ} {T U : ℝ → V → ℝ}

theorem Extension.on_secant (h : Extension S r T U) (hS : r+r < S.card)
    (ht : Template S r T) (ho : Outside q) (hf : Pencil q r F)
    (he : ∀ s ∈ S, T s q = -(-1:ℝ)^r * F (point s)) (s : ℝ) :
    F (point s) = 0 := by
  have hv := point_poly hf.form
  refine hv.cancel (offset_poly q) ho.offset_ne ?_ s
  intro t
  refine (hv.mul (offset_poly q)).cancel (polar_poly q) ho.polar_ne ?_ t
  intro u
  by_cases h₁ : offset q u = 0
  · simp [h₁]
  by_cases h₂ : polar q u = 0
  · simp [h₂]
  obtain ⟨v,a,b,ha,hq⟩ := ho.secant _ h₁ h₂
  have hz := triple (h.row u) (h.row v) hf (h.swap hS ht u v)
    (h.reciprocal hS hf.form he u) (h.reciprocal hS hf.form he v) ha hq
  simp [hz]

end Param
end Directions.Anti

