/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Exceptional.ExtraMixRoots

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Matching a symbolic point to a signed catalogue point under a fixed change of basis. -/

namespace Cert.Mixed.Extras

variable {m r : List ℕ} {w : Window} {f : Image} {R : Table}
  {t x y : ℝ} {z u v : ℂ} {i j a b : ℕ}

variable {k : Root} {p q a b : Atlas.V} {l : V.Lit}

def linear (u v z : ℂ) : ℂ :=
  ⟨u.re*z.re + v.re*z.im,u.im*z.re + v.im*z.im⟩

theorem linear_equiv (hd : det u v ≠ 0) :
    ∃ F : PlaneMap, F 0 = 0 ∧ ∀ z, F z = linear u v z := by
  refine ⟨changeAxes u.re v.re u.im v.im 0 0 (by rw [mul_comm v.re]; exact hd),?_,?_⟩
  · apply Complex.ext <;> simp [changeAxes]
  intro z
  apply Complex.ext <;> simp [changeAxes,linear,linearXY]

def safe (l : V.Lit) := Scalar.safe l.x && Scalar.safe l.y && Scalar.safe l.d

def coordinate (k : Root) (l : V.Lit) (x y z : Scalar) : Bool :=
  let ev := Scalar.specialize k.field k.raw
  let m := Scalar.mul k.field
  ((m x (ev l.x)).add (m y (ev l.y))).same (m z (ev l.d))

theorem coordinate_at {p q r : Scalar} {a b c : ℝ}
    (hp : p.At k.field a) (hq : q.At k.field b) (hr : r.At k.field c)
    (h : l.val.At k.value z) (hs : safe l = true)
    (he : coordinate k l p q r = true) : a*z.re + b*z.im = c := by
  simp only [safe,Bool.and_eq_true] at hs
  obtain ⟨d,hd,hn,hx,hy⟩ := h
  have h₁ := hp.mul (Scalar.specialize_sound k.at_value hs.1.1 hx)
  have h₂ := hq.mul (Scalar.specialize_sound k.at_value hs.1.2 hy)
  have h₃ := hr.mul (Scalar.specialize_sound k.at_value hs.2 hd)
  have h' := (h₁.add h₂).eq_of_same h₃ he
  apply mul_left_cancel₀ hn
  linear_combination h'

def equal (k : Root) (a b : Atlas.V) (l : V.Lit) (p : Atlas.V) : Bool :=
  p.good && coordinate k l (Scalar.re a) (Scalar.re b) (Scalar.re p) &&
    coordinate k l (Scalar.im a) (Scalar.im b) (Scalar.im p)

def signed (k : Root) (a b : Atlas.V) (l : V.Lit) (p : Atlas.V) : Bool :=
  equal k a b l p || equal k a b l p.neg

theorem equal_at (ha : a.good = true) (hb : b.good = true)
    (h : l.val.At k.value z) (hs : safe l = true) (he : equal k a b l p = true) :
    linear (a.eval k.field) (b.eval k.field) z = p.eval k.field := by
  simp only [equal,Bool.and_eq_true] at he
  apply Complex.ext
  · exact coordinate_at (Scalar.re_at _ ha) (Scalar.re_at _ hb) (Scalar.re_at _ he.1.1)
      h hs he.1.2
  exact coordinate_at (Scalar.im_at _ ha) (Scalar.im_at _ hb) (Scalar.im_at _ he.1.1)
    h hs he.2

theorem signed_at (ha : a.good = true) (hb : b.good = true)
    (h : l.val.At k.value z) (hs : safe l = true) (he : signed k a b l p = true) :
    linear (a.eval k.field) (b.eval k.field) z = p.eval k.field ∨
    linear (a.eval k.field) (b.eval k.field) z = -p.eval k.field := by
  rcases Bool.or_eq_true_iff.mp he with hh|hh
  · exact Or.inl (equal_at ha hb h hs hh)
  right
  rw [← Atlas.V.neg_eval]
  exact equal_at ha hb h hs hh

end Cert.Mixed.Extras


end Directions.Critical
