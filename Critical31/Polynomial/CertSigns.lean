/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Polynomial.CertInput

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

variable {t x y : ℝ}

/-- A positive radix expansion with all digits below half the radix.
The fuel is a computational limit. Failure is always permitted. -/
def digits (n : ℤ) : ℕ → Bool
  | 0 => n == 0
  | k+1 => if n == 0 then true else
      decide (2 * (n % (base:ℤ)) < (base:ℤ)) && digits (n / (base:ℤ)) k

theorem digit_small {a : ℤ} (ha : 2*a.natAbs < base)
    (hd : 2*(a % (base:ℤ)) < (base:ℤ)) : 0 ≤ a := by
  by_contra! h
  have ht : (a + base*1) % (base:ℤ) = a+(base:ℤ)*1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.add_mul_emod_self_left] at ht
  omega

theorem Tracks.positive {n : ℤ} {m k : ℕ} (h : Tracks t n m x) (ht : 0 < t)
    (hm : 2*m < base) (hd : digits n k = true) (hn : n ≠ 0) : 0 < x := by
  induction h generalizing k with
  | zero => exact False.elim (hn rfl)
  | @step a n m x h ih =>
    cases k with
    | zero => exact False.elim (hn (by simpa [digits] using hd))
    | succ k =>
      simp only [digits,beq_iff_eq,ite_eq_right hn,Bool.and_eq_true,decide_eq_true_eq] at hd
      obtain ⟨hd,hl⟩ := hd
      rw [Int.add_mul_emod_self_left] at hd
      have ha := digit_small (a:=a) (by omega) hd
      rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast base_pos.ne'),
        Int.ediv_eq_zero_of_lt ha (by omega),zero_add] at hl
      by_cases he : n = 0
      · rw [h.exact_zero (by omega) he,mul_zero,add_zero]
        exact_mod_cast (show 0 < a by rw [he,mul_zero,add_zero] at hn;omega)
      exact add_pos_of_nonneg_of_pos (by exact_mod_cast ha)
        (mul_pos ht (ih (by omega) hl he))

namespace Poly

def positive (p : Poly) : Bool :=
  decide (2*p.h < base) && p.v != 0 && digits p.v 128

def nonneg (p : Poly) : Bool := p.vanishes || p.positive

variable {p : Poly}
theorem At.positive (h : p.At t x) (ht : 0 < t) (hc : p.positive = true) : 0 < x := by
  obtain ⟨m,hm,ha⟩ := h
  simp only [Poly.positive,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hc
  exact ha.positive ht (by omega) hc.2 hc.1.2

theorem At.nonneg (h : p.At t x) (ht : 0 < t) (hc : p.nonneg = true) : 0 ≤ x := by
  rcases Bool.or_eq_true_iff.mp hc with a|a
  · exact (h.vanish a).ge
  exact (h.positive ht a).le

end Poly

namespace Frac

/-- A smaller representative may replace the old one if the new denominator
divides the old one and the crossed products agree. -/
def reduces (g f : Frac) (q : List ℤ) : Bool :=
  (f.den - g.den * Poly.coeffs q).vanishes &&
  (f.num * g.den - g.num * f.den).vanishes

structure Literal where
  num : List ℤ
  den : List ℤ

def Literal.val (w : Literal) : Frac := ⟨Poly.coeffs w.num,Poly.coeffs w.den⟩

theorem At.reduce {f : Frac} (h : f.At t x) (w : Literal) (q : List ℤ)
    (ok : w.val.reduces f q = true) : w.val.At t x := by
  obtain ⟨n,d,hn,hd,he,rfl⟩ := h
  obtain ⟨a,ha⟩ := Poly.atCoeffs t w.num
  obtain ⟨b,hb⟩ := Poly.atCoeffs t w.den
  obtain ⟨c,hc⟩ := Poly.atCoeffs t q
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ok
  have e := hd.same (hb.mul hc) h1
  have hne : b ≠ 0 := fun h => he (by rw [e,h,zero_mul])
  exact ⟨_,_,ha,hb,hne,(div_eq_div_iff he hne).mpr ((hn.mul hb).same (ha.mul hd) h2)⟩

end Frac

end Cert

end Directions.Critical
