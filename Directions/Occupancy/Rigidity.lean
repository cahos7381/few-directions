module

public import Directions.Occupancy.GraphFamily

/-!
# Rational graphs determined by three samples

For circle and hyperbola the same family occurs over different fields:
     y (b - c x) = x (x - a).
The non-cancellation condition is b ≠ ac. We only use samples with x ≠ 0.
For parabola the family is y (x-c) = x² + a x + b.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Grid

variable {K : Type*} [Field K]

theorem quadratic_vanish {a b c x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a * x ^ 2 + b * x + c = 0)
    (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : a * (x + y) + b = 0 :=
    (mul_eq_zero.mp (show (x - y) * (a * (x + y) + b) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)
  have h2 : a * (x + z) + b = 0 :=
    (mul_eq_zero.mp (show (x - z) * (a * (x + z) + b) = 0 by
      linear_combination hx - hz)).resolve_left (sub_ne_zero.mpr hxz)
  have ha : a = 0 := (mul_eq_zero.mp (show a * (y - z) = 0 by
    linear_combination h1 - h2)).resolve_right (sub_ne_zero.mpr hyz)
  subst a
  simp only [zero_mul, zero_add] at h1 hx
  subst b
  exact ⟨rfl, rfl, by simpa using hx⟩

@[ext] structure Ratio (K : Type*) where
  a : K
  b : K
  c : K
deriving DecidableEq

namespace Ratio

def Good (f : Ratio K) : Prop := f.b ≠ f.a * f.c

structure At (f : Ratio K) (x y : K) : Prop where
  nz : x ≠ 0
  den : f.b - f.c * x ≠ 0
  eq : y * (f.b - f.c * x) = x * (x - f.a)

variable {f g : Ratio K} {x y z u v w : K}

theorem At.unique (h : f.At x y) (h' : f.At x z) : y = z :=
  mul_right_cancel₀ h.den (h.eq.trans h'.eq.symm)

theorem At.cross (h : f.At x y) (h' : g.At x y) :
    (f.c - g.c) * x ^ 2 + (g.b - f.b + f.a * g.c - g.a * f.c) * x +
      (g.a * f.b - f.a * g.b) = 0 := by
  apply mul_left_cancel₀ h.nz
  rw [mul_zero]
  linear_combination (f.b - f.c * x) * h'.eq - (g.b - g.c * x) * h.eq

theorem rigid (good : f.Good) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : f.At x u) (hy : f.At y v) (hz : f.At z w)
    (hx' : g.At x u) (hy' : g.At y v) (hz' : g.At z w) : f = g := by
  obtain ⟨hc, hb, ha⟩ := quadratic_vanish hxy hxz hyz (hx.cross hx') (hy.cross hy') (hz.cross hz')
  have hec := sub_eq_zero.mp hc
  rw [← hec] at hb
  have hea : f.a = g.a := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr good)
    rw [zero_mul]
    linear_combination -ha - f.a * hb
  rw [← hea] at hb
  exact Ratio.ext hea (by linear_combination -hb) hec

def realRel (f : Ratio ℝ) (p : Pt) : Prop := f.At p.1 p.2

theorem real_orderable (f : Ratio ℝ) : Orderable f.realRel := by
  apply orderable_of_quadratic (u := ⟨1, -f.a, 0⟩) (v := ⟨0, -f.c, f.b⟩)
  intro p hp
  have hd := hp.den
  have he := hp.eq
  refine ⟨?_, ?_⟩
  · simpa [Quad.eval, sub_eq_add_neg, add_comm] using hd
  · unfold Quad.eval
    dsimp
    linear_combination he

/-- Pass to a real chart. The chart parametrization must be injective. -/
def chartRel (F : ℝ → K) (f : Ratio K) (p : Pt) : Prop := f.At (F p.1) (F p.2)

theorem chart_rigid {F : ℝ → K} (hinj : Function.Injective F)
    {I : Finset (Ratio K)} (hgood : ∀ f ∈ I, f.Good) :
    DeterminedByThree (chartRel F) I := by
  intro f hf g _ p q r hpq hpr hqr hp hq hr hp' hq' hr'
  have hne : ∀ {p q : Pt}, p ≠ q → chartRel F f p → chartRel F f q → F p.1 ≠ F q.1 := by
    intro p q hn h1 h2 he
    apply hn
    refine Prod.ext (hinj he) (hinj ?_)
    unfold chartRel at h1 h2
    rw [he] at h1
    exact h1.unique h2
  exact rigid (hgood _ hf) (hne hpq hp hq) (hne hpr hp hr) (hne hqr hq hr)
    hp hq hr hp' hq' hr'

end Ratio

@[ext] structure Parabolic where
  a : ℝ
  b : ℝ
  c : ℝ
deriving DecidableEq

namespace Parabolic

def Good (f : Parabolic) : Prop := f.c ^ 2 + f.a * f.c + f.b ≠ 0

structure At (f : Parabolic) (p : Pt) : Prop where
  den : p.1 - f.c ≠ 0
  eq : p.2 * (p.1 - f.c) = p.1 ^ 2 + f.a * p.1 + f.b

variable {f g : Parabolic} {p q r : Pt}

theorem At.ne (hp : f.At p) (hq : f.At q) (hne : p ≠ q) : p.1 ≠ q.1 := by
  intro he
  have hq' := hq.eq
  rw [← he] at hq'
  exact hne (Prod.ext he (mul_right_cancel₀ hp.den (hp.eq.trans hq'.symm)))

theorem At.cross (h : f.At p) (h' : g.At p) :
    (f.a - g.a + f.c - g.c) * p.1 ^ 2 +
    (f.b - g.b - f.a * g.c + g.a * f.c) * p.1 + (g.b * f.c - f.b * g.c) = 0 := by
  linear_combination (p.1 - f.c) * h'.eq - (p.1 - g.c) * h.eq

theorem rigid {I : Finset Parabolic} (hgood : ∀ f ∈ I, f.Good) :
    DeterminedByThree At I := by
  intro f hf g _ p q r hpq hpr hqr hp hq hr hp' hq' hr'
  obtain ⟨h2, h1, h0⟩ := quadratic_vanish (hp.ne hq hpq) (hp.ne hr hpr) (hq.ne hr hqr)
    (hp.cross hp') (hq.cross hq') (hr.cross hr')
  have hc : f.c = g.c := by
    apply mul_right_cancel₀ (hgood f hf)
    linear_combination f.c ^ 2 * h2 + f.c * h1 + h0
  rw [← hc] at h2 h1
  have ha : f.a = g.a := by linear_combination h2
  rw [← ha] at h1
  exact Parabolic.ext ha (by linear_combination h1) hc

theorem orderable (f : Parabolic) : Orderable f.At := by
  apply orderable_of_quadratic (u := ⟨1, f.a, f.b⟩) (v := ⟨0, 1, -f.c⟩)
  intro p hp
  exact ⟨by simpa [Quad.eval, sub_eq_add_neg] using hp.den,
    by simpa [Quad.eval, sub_eq_add_neg] using hp.eq⟩

end Parabolic
end Grid
end Directions
