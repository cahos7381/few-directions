/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Polynomial.CertLookup

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

variable {t : ℝ} {p : Problem} {s : Poly}

/-- Each reason certifies that one more polynomial cannot vanish under the
constraints. The last test uses strict inequalities with positive weights. -/
inductive Exclusion where
  | sign
  | divides (i : ℕ) (multiplier : List ℤ)
  | across (i : ℕ) (pairs : List Pair)
  | combine (a : List ℤ) (weights : List (ℕ × List ℤ))

def Exclusion.test (p : Problem) (s : Poly) : Exclusion → Bool
  | .sign => s.away
  | .divides i a => (p.n i - s * Poly.coeffs a).vanishes
  | .across i l => pairCheck (Pair.good s) (p.row i) l
  | .combine a l =>
    weighted l &&
    (if l.isEmpty then (s * Poly.coeffs a).positive
     else (s * Poly.coeffs a - blend p l).nonneg)

theorem Exclusion.refute {c : Exclusion} (h : p.Holds t) (ht : 0 < t)
    (hs : s.At t 0) (hc : test p s c = true) : False := by
  cases c with
  | sign => exact hs.ne_of_away ht hc rfl
  | divides i a =>
    obtain ⟨x,hx,he⟩ := h.known i
    obtain ⟨y,hy⟩ := Poly.atCoeffs t a
    exact he ((hx.same (hs.mul hy) hc).trans (zero_mul _))
  | across i l =>
    obtain ⟨q,hq,hq'⟩ := h.hits i
    obtain ⟨c,hc'⟩ := pairCheck_get (f:=Pair.good s) (l:=p.row i) (r:=l) hc hq
    exact Pair.impossible hs hq' ht hc'
  | combine a l =>
    rw [test,Bool.and_eq_true] at hc
    obtain ⟨x,hx⟩ := Poly.atCoeffs t a
    have he := hc.2
    by_cases h0 : l = []
    · rw [h0] at he
      have hp := (hs.mul hx).positive ht he
      rw [zero_mul] at hp
      exact lt_irrefl _ hp
    have hb : l.isEmpty = false := List.isEmpty_eq_false_iff.mpr h0
    rw [hb] at he
    obtain ⟨y,hy,_,hp⟩ := blend_nonneg h ht hc.1
    have hm := ((hs.mul hx).sub hy).nonneg ht he
    rw [zero_mul,zero_sub,neg_nonneg] at hm
    exact (hp h0).not_ge hm

def times : List (List ℤ × Exclusion) → Poly
  | [] => 1
  | (l,_)::r => Poly.coeffs l * times r

theorem times_ne {l : List (List ℤ × Exclusion)} (h : p.Holds t) (ht : 0 < t)
    (hc : l.all (fun a => Exclusion.test p (Poly.coeffs a.1) a.2) = true) :
    (times l).Ne t := by
  induction l with
  | nil => exact ⟨1,Poly.at1 _,one_ne_zero⟩
  | cons a l ih =>
    obtain ⟨w,b⟩ := a
    rw [List.all_cons,Bool.and_eq_true] at hc
    obtain ⟨x,hx,hx'⟩ := ih hc.2
    obtain ⟨y,hy⟩ := Poly.atCoeffs t w
    have he : y ≠ 0 := by
      rintro rfl
      exact Exclusion.refute h ht hy hc.1
    exact ⟨_,hy.mul hx,mul_ne_zero he hx'⟩

/-- The polynomial is either handled directly or checked as a product
of nonvanishing factors. Factors need not be irreducible. -/
inductive Avoid where
  | now (e : Exclusion)
  | product (c : ℤ) (l : List (List ℤ × Exclusion))

def Avoid.test (p : Problem) (s : Poly) : Avoid → Bool
  | .now e => Exclusion.test p s e
  | .product c l =>
    c != 0 && (s - Poly.ofInt c * times l).vanishes &&
      l.all (fun a => Exclusion.test p (Poly.coeffs a.1) a.2)

theorem Avoid.refute {c : Avoid} (h : p.Holds t) (ht : 0 < t)
    (hs : s.At t 0) (hc : test p s c = true) : False := by
  cases c with
  | now e => exact Exclusion.refute h ht hs hc
  | product c l =>
    simp only [test,Bool.and_eq_true,bne_iff_ne] at hc
    obtain ⟨x,hx,hx'⟩ := times_ne h ht hc.2
    have hcn : (c:ℝ) ≠ 0 := by exact_mod_cast hc.1.1
    exact mul_ne_zero hcn hx' (hs.same ((Poly.atInt t c).mul hx) hc.1.2).symm

/-- A short algebraic refutation. There is no irreducibility, gcd,
real-root isolation or polynomial factorization oracle in the checker. -/
inductive Refutation where
  | nonpos (i : ℕ)
  | zero (i : ℕ)
  | row (i : ℕ) (rules : List Avoid)
  | general (e : Exclusion)

def Problem.check (p : Problem) : Refutation → Bool
  | .nonpos i => (-(p.pos[i]?.getD 1)).nonneg
  | .zero i => (p.n i).vanishes
  | .row i rules => pairCheck (Avoid.test p) (p.row i) rules
  | .general e => Exclusion.test p 0 e

theorem Problem.refute (h : p.Holds t) (ht : 0 < t) (c : Refutation)
    (hc : p.check c = true) : False := by
  cases c with
  | nonpos i =>
    obtain ⟨x,hx,hp⟩ := h.posAt i
    exact hp.not_ge (neg_nonneg.mp (hx.neg.nonneg ht hc))
  | zero i =>
    obtain ⟨x,hx,he⟩ := h.known i
    exact he (hx.vanish hc)
  | row i rules =>
    obtain ⟨q,hq,hq'⟩ := h.hits i
    obtain ⟨c,hc'⟩ := pairCheck_get (f:=Avoid.test p) (l:=p.row i) (r:=rules) hc hq
    exact Avoid.refute h ht hq' hc'
  | general e => exact Exclusion.refute h ht (Poly.at0 t) hc

end Cert

end Directions.Critical
