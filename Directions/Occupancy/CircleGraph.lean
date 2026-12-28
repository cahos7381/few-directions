module

public import Directions.Occupancy.Chart

/-!
# The complex rational graph in a real chart

Substitute X = (1 + ix)/(1 - ix) and likewise for Y. Clearing denominators
gives two complex quadratics U,V with U(x)=y V(x) and V(x) nonzero.
A real or imaginary projection keeps at least half of all samples.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Grid

def Quad.realPart (q : Quad ℂ) : Quad ℝ := ⟨q.a.re, q.b.re, q.c.re⟩
def Quad.imagPart (q : Quad ℂ) : Quad ℝ := ⟨q.a.im, q.b.im, q.c.im⟩

theorem Quad.real_eval (q : Quad ℂ) (x : ℝ) :
    (q.eval x).re = q.realPart.eval x := by
  simp [Quad.eval, Quad.realPart, ← ofReal_pow]

theorem Quad.imag_eval (q : Quad ℂ) (x : ℝ) :
    (q.eval x).im = q.imagPart.eval x := by
  simp [Quad.eval, Quad.imagPart, ← ofReal_pow]

namespace Ratio

def lhs (f : Ratio ℂ) : Quad ℂ :=
  ⟨(f.b + f.c) * I ^ 2, -2 * f.b * I, f.b - f.c⟩

def rhs (f : Ratio ℂ) : Quad ℂ :=
  ⟨(1 + f.a) * I ^ 2, 2 * I, 1 - f.a⟩

def num (f : Ratio ℂ) : Quad ℂ :=
  ⟨f.rhs.a - f.lhs.a, f.rhs.b - f.lhs.b, f.rhs.c - f.lhs.c⟩

def den (f : Ratio ℂ) : Quad ℂ :=
  ⟨I * (f.rhs.a + f.lhs.a), I * (f.rhs.b + f.lhs.b), I * (f.rhs.c + f.lhs.c)⟩

theorem lhs_eval (f : Ratio ℂ) (x : ℝ) :
    f.lhs.eval x = (f.b - f.c * wrap x) * (conj (axis x)) ^ 2 := by
  have he : wrap x * conj (axis x) = axis x := div_mul_cancel₀ _ (by simpa using axis_ne x)
  calc
    _ = (f.b * conj (axis x) - f.c * axis x) * conj (axis x) := by
      rw [axis_conj]
      unfold Quad.eval lhs axis
      dsimp
      ring
    _ = _ := by linear_combination f.c * conj (axis x) * he

theorem rhs_eval (f : Ratio ℂ) (x : ℝ) :
    f.rhs.eval x = wrap x * (wrap x - f.a) * (conj (axis x)) ^ 2 := by
  have he : wrap x * conj (axis x) = axis x := div_mul_cancel₀ _ (by simpa using axis_ne x)
  calc
    _ = axis x * (axis x - f.a * conj (axis x)) := by
      rw [axis_conj]
      unfold Quad.eval rhs axis
      dsimp
      ring
    _ = _ := by
      linear_combination -(axis x + wrap x * conj (axis x) - f.a * conj (axis x)) * he

theorem num_eval (f : Ratio ℂ) (x : ℝ) :
    f.num.eval x = f.rhs.eval x - f.lhs.eval x := by unfold Quad.eval num; dsimp; ring

theorem den_eval (f : Ratio ℂ) (x : ℝ) :
    f.den.eval x = I * (f.rhs.eval x + f.lhs.eval x) := by unfold Quad.eval den; dsimp; ring

theorem converted {f : Ratio ℂ} {p : Pt} (h : chartRel wrap f p) :
    f.den.eval p.1 ≠ 0 ∧ (p.2 : ℂ) * f.den.eval p.1 = f.num.eval p.1 := by
  have he : wrap p.2 * f.lhs.eval p.1 = f.rhs.eval p.1 := by
    rw [lhs_eval, rhs_eval, ← mul_assoc, h.eq]
  have hl : f.lhs.eval p.1 ≠ 0 := by
    rw [lhs_eval]
    exact mul_ne_zero h.den (pow_ne_zero _ (by simpa using axis_ne p.1))
  rw [den_eval, num_eval]
  constructor
  · apply mul_ne_zero I_ne_zero
    rw [← he, ← add_one_mul]
    exact mul_ne_zero (fun ht => wrap_not_vertical p.2 (eq_neg_of_add_eq_zero_left ht)) hl
  · have hv : wrap p.2 * conj (axis p.2) = axis p.2 :=
      div_mul_cancel₀ _ (by simpa using axis_ne p.2)
    rw [axis_conj, axis] at hv
    linear_combination (1 - (p.2 : ℂ) * I) * he - f.lhs.eval p.1 * hv

theorem complex_orderable (f : Ratio ℂ) : Orderable (chartRel wrap f) := by
  intro S hs
  obtain ⟨T, ht, hc, hr | hi⟩ := split S (fun p => (f.den.eval p.1).re ≠ 0)
  · have hq : ∀ p ∈ T, QuadraticSample f.num.realPart f.den.realPart p := by
      intro p hp
      obtain ⟨_, h⟩ := converted (hs _ (ht hp))
      rw [QuadraticSample, ← Quad.real_eval, ← Quad.real_eval]
      exact ⟨hr p hp, by simpa using congrArg Complex.re h⟩
    obtain ⟨U, hu, hn, ho⟩ := Fraction.extract hq
    exact ⟨_, hu.trans ht, by omega, ho⟩
  · have hq : ∀ p ∈ T, QuadraticSample f.num.imagPart f.den.imagPart p := by
      intro p hp
      obtain ⟨hn, h⟩ := converted (hs _ (ht hp))
      rw [QuadraticSample, ← Quad.imag_eval, ← Quad.imag_eval]
      exact ⟨fun he => hn (Complex.ext (not_not.mp (hi p hp)) he),
        by simpa using congrArg Complex.im h⟩
    obtain ⟨U, hu, hn, ho⟩ := Fraction.extract hq
    exact ⟨_, hu.trans ht, by omega, ho⟩

end Ratio
end Grid
end Directions
