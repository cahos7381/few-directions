/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasVector

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Integer arithmetic for homogeneous vectors over the reals. -/

namespace Atlas

open Complex

variable {P Q : Finset ℂ} {F : PlaneMap} {x y z w : ℂ} {D : Finset ℂ}
  {A B : Finset ℝ} {d : ℕ} {p q u v : V} {W : List (List V)} {R S : List V}

/-- A sufficient nonvanishing test for $a+b\sqrt d$, also valid for square $d$. -/
def apart (d : ℕ) (a b : ℤ) : Bool := a*a != (d:ℤ)*b*b

theorem apart_sound {a b : ℤ} (h : apart d a b = true) :
    (a:ℝ) + b * Real.sqrt d ≠ 0 := by
  intro he
  have ha : (a:ℝ) = -(b*Real.sqrt d) := eq_neg_of_add_eq_zero_left he
  have hh : (a:ℝ)*a = (d:ℝ)*b*b := by
    rw [ha,neg_mul_neg,←sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  have hi : a*a = (d:ℤ)*b*b := by exact_mod_cast hh
  simp [apart,hi] at h

namespace V

def good (p : V) : Bool := p.den != 0

def live (d : ℕ) (p : V) : Bool :=
  p.good && (apart d p.xa p.xb || apart d p.ya p.yb)

def neg (p : V) : V := ⟨-p.xa,-p.xb,-p.ya,-p.yb,p.den⟩

def add (p q : V) : V :=
  ⟨p.xa*q.den + q.xa*p.den,p.xb*q.den + q.xb*p.den,
    p.ya*q.den + q.ya*p.den,p.yb*q.den + q.yb*p.den,p.den*q.den⟩

def sub (p q : V) : V := p.add q.neg

def da (d : ℕ) (p q : V) : ℤ :=
  p.xa*q.ya - p.ya*q.xa + (d : ℤ) * (p.xb*q.yb - p.yb*q.xb)

def db (p q : V) : ℤ :=
  p.xa*q.yb + p.xb*q.ya - p.ya*q.xb - p.yb*q.xa

def parallel (d : ℕ) (p q : V) : Bool := da d p q == 0 && db p q == 0

def independent (d : ℕ) (p q : V) : Bool :=
  p.good && q.good && apart d (p.da d q) (p.db q)

theorem den_ne (h : p.good = true) : (p.den:ℝ) ≠ 0 := by
  have hi : p.den ≠ 0 := by simpa [good] using h
  exact_mod_cast hi

theorem live_sound (h : p.live d = true) : p.eval d ≠ 0 := by
  obtain ⟨hg,hh⟩ := Bool.and_eq_true_iff.mp h
  intro he
  obtain ⟨hx,hy⟩ := Complex.ext_iff.mp he
  rcases Bool.or_eq_true_iff.mp hh with h|h
  · exact div_ne_zero (apart_sound h) (den_ne hg) hx
  exact div_ne_zero (apart_sound h) (den_ne hg) hy

theorem neg_eval (d : ℕ) (p : V) : p.neg.eval d = -p.eval d := by
  apply Complex.ext <;> simp [neg,eval] <;> ring

theorem add_eval (d : ℕ) (hp : p.good = true) (hq : q.good = true) :
    (p.add q).eval d = p.eval d + q.eval d := by
  have hp' := den_ne hp
  have hq' := den_ne hq
  apply Complex.ext <;> simp [add,eval] <;> field_simp <;> ring

theorem sub_eval (d : ℕ) (hp : p.good = true) (hq : q.good = true) :
    (p.sub q).eval d = p.eval d - q.eval d := by
  rw [sub,add_eval d hp (show q.neg.good = true from hq),neg_eval,sub_eq_add_neg]

theorem det_eval (d : ℕ) (p q : V) :
    det (p.eval d) (q.eval d) =
      ((da d p q:ℝ) + db p q * Real.sqrt d) / (p.den*q.den:ℝ) := by
  simp only [det,eval,div_mul_div_comm,←sub_div,da,db]
  push_cast
  congr 1
  have hh : Real.sqrt d ^ 2 = (d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  linear_combination
    ((p.xb:ℝ) * q.yb - (p.yb:ℝ) * q.xb) * hh

theorem parallel_sound (h : p.parallel d q = true) :
    det (p.eval d) (q.eval d) = 0 := by
  simp only [parallel,Bool.and_eq_true,beq_iff_eq] at h
  simp [det_eval,h.1,h.2]

theorem independent_sound (h : p.independent d q = true) :
    det (p.eval d) (q.eval d) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h₁
  rw [det_eval]
  exact div_ne_zero (apart_sound h₂) (mul_ne_zero (den_ne hp) (den_ne hq))

end V

end Atlas


end Directions.Critical
