/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Polynomial.CertPoly
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

variable {t x y : ℝ}

namespace Poly

theorem at0 (t : ℝ) : (0:Poly).At t 0 := ⟨_,le_rfl,Tracks.zero⟩

theorem at1 (t : ℝ) : (1:Poly).At t 1 := by
  have h := atInt t 1
  rw [Int.cast_one] at h
  exact h

theorem atCoeffs (t : ℝ) (l : List ℤ) : ∃ x, (coeffs l).At t x := by
  induction l with
  | nil => exact ⟨0,at0 _⟩
  | cons a l ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨_,(atInt t a).add ((atX t).mul hx)⟩

def Pos (p : Poly) (t : ℝ) := ∃ x, p.At t x ∧ 0 < x
def Ne (p : Poly) (t : ℝ) := ∃ x, p.At t x ∧ x ≠ 0

theorem Pos.ne {p : Poly} (h : p.Pos t) : p.Ne t := by
  obtain ⟨_,h,h'⟩ := h
  exact ⟨_,h,h'.ne'⟩

end Poly

/-- Arithmetic with rational functions. A representation always includes
a witness of nonvanishing for the denominator at the parameter. -/
structure Frac where
  num : Poly
  den : Poly

namespace Frac

def ofPoly (p : Poly) : Frac := ⟨p,1⟩
def ofInt (a : ℤ) : Frac := ofPoly (.ofInt a)
def X : Frac := ofPoly .X

instance (i : ℕ) : OfNat Frac i where ofNat := ofInt i
instance : Add Frac where add p q := ⟨p.num*q.den+q.num*p.den,p.den*q.den⟩
instance : Neg Frac where neg p := ⟨-p.num,p.den⟩
instance : Sub Frac where sub p q := p + -q
instance : Mul Frac where mul p q := ⟨p.num*q.num,p.den*q.den⟩
instance : Inv Frac where inv p := ⟨p.den,p.num⟩
instance : Div Frac where div p q := p * q⁻¹

def At (f : Frac) (t x : ℝ) : Prop :=
  ∃ n d, f.num.At t n ∧ f.den.At t d ∧ d ≠ 0 ∧ x = n/d

variable {f g : Frac}
theorem atPoly {p : Poly} (hp : p.At t x) : (ofPoly p).At t x :=
  ⟨x,1,hp,Poly.at1 _,one_ne_zero,(div_one _).symm⟩

theorem atX (t : ℝ) : X.At t t := atPoly (Poly.atX t)
theorem atInt (t : ℝ) (z : ℤ) : (ofInt z).At t z := atPoly (Poly.atInt t z)
theorem at0 (t : ℝ) : (0:Frac).At t 0 := atPoly (Poly.at0 t)
theorem at1 (t : ℝ) : (1:Frac).At t 1 := atPoly (Poly.at1 t)

theorem At.add (h : f.At t x) (k : g.At t y) : (f+g).At t (x+y) := by
  obtain ⟨n,d,hn,hd,hx,rfl⟩ := h
  obtain ⟨m,c,hm,hc,hy,rfl⟩ := k
  exact ⟨_,_,(hn.mul hc).add (hm.mul hd),hd.mul hc,mul_ne_zero hx hy,
    by field_simp⟩

theorem At.neg (h : f.At t x) : (-f).At t (-x) := by
  obtain ⟨n,d,hn,hd,hx,rfl⟩ := h
  exact ⟨_,_,hn.neg,hd,hx,(neg_div ..).symm⟩

theorem At.sub (h : f.At t x) (k : g.At t y) : (f-g).At t (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem At.mul (h : f.At t x) (k : g.At t y) : (f*g).At t (x*y) := by
  obtain ⟨n,d,hn,hd,hx,rfl⟩ := h
  obtain ⟨m,c,hm,hc,hy,rfl⟩ := k
  exact ⟨_,_,hn.mul hm,hd.mul hc,mul_ne_zero hx hy,div_mul_div_comm ..⟩

theorem At.inv (h : f.At t x) (hx : x ≠ 0) : f⁻¹.At t x⁻¹ := by
  obtain ⟨n,d,hn,hd,hx',rfl⟩ := h
  exact ⟨_,_,hd,hn,fun e => hx (by rw [e,zero_div]),inv_div ..⟩

theorem At.div (h : f.At t x) (k : g.At t y) (hy : y ≠ 0) : (f/g).At t (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv hy)

def sign (f : Frac) : Poly := f.num * f.den

theorem At.pos (h : f.At t x) (hx : 0 < x) : f.sign.Pos t := by
  obtain ⟨n,d,hn,hd,he,rfl⟩ := h
  refine ⟨_,hn.mul hd,?_⟩
  have hp := mul_pos hx (sq_pos_of_ne_zero he)
  rwa [sq,← mul_assoc,div_mul_cancel₀ _ he] at hp

theorem At.ne (h : f.At t x) (hx : x ≠ 0) : f.num.Ne t := by
  obtain ⟨n,d,hn,_,_,rfl⟩ := h
  exact ⟨_,hn,fun e => hx (by rw [e,zero_div])⟩

theorem At.den_ne (h : f.At t x) : f.den.Ne t := by
  obtain ⟨_,_,_,hd,he,_⟩ := h
  exact ⟨_,hd,he⟩

theorem At.zero (h : f.At t x) (hx : x = 0) : f.num.At t 0 := by
  obtain ⟨n,d,hn,_,he,rfl⟩ := h
  rwa [(div_eq_zero_iff.mp hx).resolve_right he] at hn

end Frac

/-- Every row of any must contain at least one zero. -/
structure Problem where
  pos : List Poly := []
  neq : List Poly := []
  any : List (List Poly) := []

structure Problem.Holds (p : Problem) (t : ℝ) : Prop where
  pos : ∀ a ∈ p.pos, a.Pos t
  neq : ∀ a ∈ p.neq, a.Ne t
  any : ∀ l ∈ p.any, ∃ a ∈ l, a.At t 0

end Cert

end Directions.Critical
