/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedStart
public import Atlas31.Models.AtlasArithmetic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exact specialization of symbolic coordinates at a real quadratic argument. -/

namespace Cert.Mixed.Extras

variable {m r : List ℕ} {w : Window} {f : Image} {R : Table}
  {t x y : ℝ} {z u v : ℂ} {i j a b : ℕ}

/-- The numerator represents $a+b\sqrt d$. The denominator stays explicit. -/
structure Scalar where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving Repr

namespace Scalar

variable {d : ℕ} {p q : Scalar} {s : List ℤ}

def val (d : ℕ) (p : Scalar) : ℝ :=
  ((p.a : ℝ) + p.b * Real.sqrt d) / p.c

def At (p : Scalar) (d : ℕ) (x : ℝ) : Prop :=
  (p.c : ℝ) ≠ 0 ∧ p.val d = x

def add (p q : Scalar) : Scalar :=
  ⟨p.a*q.c+q.a*p.c,p.b*q.c+q.b*p.c,p.c*q.c⟩

def mul (d : ℕ) (p q : Scalar) : Scalar :=
  ⟨p.a*q.a+(d:ℤ)*p.b*q.b,p.a*q.b+p.b*q.a,p.c*q.c⟩

def same (p q : Scalar) : Bool :=
  p.a*q.c == q.a*p.c && p.b*q.c == q.b*p.c

theorem At.add (h : p.At d x) (k : q.At d y) : (p.add q).At d (x+y) := by
  obtain ⟨hp,rfl⟩ := h
  obtain ⟨hq,rfl⟩ := k
  refine ⟨by simpa [Scalar.add] using mul_ne_zero hp hq,?_⟩
  simp [Scalar.add,val]
  field_simp
  ring

theorem At.mul (h : p.At d x) (k : q.At d y) : (p.mul d q).At d (x*y) := by
  obtain ⟨hp,rfl⟩ := h
  obtain ⟨hq,rfl⟩ := k
  refine ⟨by simpa [Scalar.mul] using mul_ne_zero hp hq,?_⟩
  simp [Scalar.mul,val]
  field_simp
  linear_combination
    - (p.b:ℝ) * q.b * (Real.sq_sqrt (Nat.cast_nonneg d))

theorem At.eq_of_same (h : p.At d x) (k : q.At d y) (he : p.same q = true) : x = y := by
  obtain ⟨hp,rfl⟩ := h
  obtain ⟨hq,rfl⟩ := k
  simp only [same,Bool.and_eq_true,beq_iff_eq] at he
  have h₁ : (p.a:ℝ)*q.c = (q.a:ℝ)*p.c := by exact_mod_cast he.1
  have h₂ : (p.b:ℝ)*q.c = (q.b:ℝ)*p.c := by exact_mod_cast he.2
  rw [val,val,div_eq_div_iff hp hq]
  linear_combination h₁ + Real.sqrt d * h₂

def constant (a : ℤ) : Scalar := ⟨a,0,1⟩

theorem atInt (d : ℕ) (a : ℤ) : (constant a).At d a := by simp [At,val,constant]

def specialize (d : ℕ) (p : Scalar) : List ℤ → Scalar
  | [] => constant 0
  | a::s => (constant a).add (p.mul d (specialize d p s))

def value (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::s => (a:ℝ)+t*value t s

theorem value_at (t : ℝ) (s : List ℤ) : (Poly.coeffs s).At t (value t s) := by
  induction s with
  | nil => exact Poly.at0 _
  | cons a s ih => exact (Poly.atInt _ a).add ((Poly.atX _).mul ih)

theorem specialize_at (hp : p.At d t) (s : List ℤ) :
    (specialize d p s).At d (value t s) := by
  induction s with
  | nil => simpa [value,specialize] using atInt d 0
  | cons a s ih => exact (atInt _ a).add (hp.mul ih)

/-- The compressed polynomial encoding has a size check on every comparison. -/
def safe (s : List ℤ) := (Poly.coeffs s - Poly.coeffs s).vanishes

theorem specialize_sound (hp : p.At d t) (hs : safe s = true)
    (h : (Poly.coeffs s).At t x) : (specialize d p s).At d x :=
  (h.same (value_at t s) hs).symm ▸ specialize_at hp s

def re (u : Atlas.V) : Scalar := ⟨u.xa,u.xb,u.den⟩
def im (u : Atlas.V) : Scalar := ⟨u.ya,u.yb,u.den⟩

theorem re_at {u : Atlas.V} (d : ℕ) (h : u.good = true) :
    (re u).At d (u.eval d).re := ⟨Atlas.V.den_ne h,rfl⟩

theorem im_at {u : Atlas.V} (d : ℕ) (h : u.good = true) :
    (im u).At d (u.eval d).im := ⟨Atlas.V.den_ne h,rfl⟩

end Scalar

end Cert.Mixed.Extras


end Directions.Critical
