/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasArithmetic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Signs of determinants and orientations in the real embedding of a quadratic field. -/

namespace Atlas

def signReal (r : ℝ) : ℤ := if 0 < r then 1 else if r < 0 then -1 else 0

theorem signReal_pos {r : ℝ} : signReal r = 1 ↔ 0 < r := by
  unfold signReal
  split_ifs <;> simp_all

theorem signReal_neg {r : ℝ} : signReal r = -1 ↔ r < 0 := by
  unfold signReal
  split
  · next h => simp [h.not_gt]
  simp

theorem signReal_zero {r : ℝ} : signReal r = 0 ↔ r = 0 := by
  rcases lt_trichotomy r 0 with h|h|h
  · simp [signReal,h,h.not_gt,h.ne]
  · simp [h,signReal]
  simp [signReal,h,h.ne']

def quadPos (d : ℕ) (a b : ℤ) : Bool :=
  if b=0 then decide (0<a)
  else if 0 ≤ b then 0<a || a*a < (d:ℤ)*b*b
  else 0<a && (d:ℤ)*b*b < a*a

theorem quadPos_iff (d : ℕ) (a b : ℤ) :
    quadPos d a b = true ↔ 0 < (a:ℝ) + b * Real.sqrt d := by
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have he : ((b:ℝ) * Real.sqrt d)^2 = (d:ℝ)*b*b := by
    rw [mul_pow,Real.sq_sqrt hd];ring
  unfold quadPos
  split
  · next h => simp [h]
  split
  · next hb =>
      have hb' : 0 ≤ (b:ℝ) * Real.sqrt d :=
        mul_nonneg (by exact_mod_cast hb) (Real.sqrt_nonneg _)
      rcases lt_or_ge 0 a with ha|ha
      · have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
        simp [ha,add_pos_of_pos_of_nonneg ha' hb']
      have ha' : (a:ℝ) ≤ 0 := by exact_mod_cast ha
      simp only [Bool.or_eq_true,decide_eq_true_eq,ha.not_gt,false_or]
      rw [add_comm,← neg_lt_iff_pos_add,← sq_lt_sq₀ (neg_nonneg.mpr ha') hb',neg_sq,he,sq]
      norm_cast
  next hb =>
    have hb' : (b:ℝ) * Real.sqrt d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_le.mp hb).le) (Real.sqrt_nonneg _)
    rcases lt_or_ge 0 a with ha|ha
    · have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
      simp only [Bool.and_eq_true,decide_eq_true_eq,ha,true_and]
      rw [←neg_lt_iff_pos_add,←sq_lt_sq₀ (neg_nonneg.mpr hb') ha'.le,neg_sq,he,sq]
      norm_cast
    have ha' : (a:ℝ) ≤ 0 := by exact_mod_cast ha
    simp [ha.not_gt,(add_nonpos ha' hb').not_gt]

def quadSign (d : ℕ) (a b : ℤ) : ℤ :=
  if quadPos d a b then 1 else if quadPos d (-a) (-b) then -1 else 0

theorem quadSign_eq (d : ℕ) (a b : ℤ) :
    quadSign d a b = signReal ((a:ℝ)+b*Real.sqrt d) := by
  unfold quadSign signReal
  simp only [quadPos_iff,Int.cast_neg,neg_mul,←neg_add,neg_pos]

private theorem sign_fraction (a b : ℝ) : signReal (a*b) = signReal (a/b) := by
  simp only [signReal,mul_pos_iff,mul_neg_iff,div_pos_iff,div_neg_iff]

namespace V

def sdet (d : ℕ) (p q : V) : ℤ :=
  quadSign d (p.da d q * (p.den*q.den)) (p.db q * (p.den*q.den))

theorem sdet_eq (d : ℕ) (p q : V) :
    p.sdet d q = signReal (det (p.eval d) (q.eval d)) := by
  rw [sdet,quadSign_eq,det_eval,←sign_fraction]
  push_cast
  congr 1
  ring

def sturn (d : ℕ) (p q r : V) : ℤ := (q.sub p).sdet d (r.sub p)

theorem sturn_eq {p q r : V} (d : ℕ) (hp : p.good = true) (hq : q.good = true)
    (hr : r.good = true) :
    p.sturn d q r = signReal (turn (p.eval d) (q.eval d) (r.eval d)) := by
  rw [sturn,sdet_eq,sub_eval d hq hp,sub_eval d hr hp,turn]

end V

end Atlas


end Directions.Critical
