/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Polynomial.CertRefute
public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

/-- A two-dimensional point with a common polynomial denominator. -/
structure V where
  x : Poly
  y : Poly
  d : Poly

namespace V

def At (v : V) (t : ℝ) (z : ℂ) : Prop :=
  ∃ d, v.d.At t d ∧ d ≠ 0 ∧ v.x.At t (d*z.re) ∧ v.y.At t (d*z.im)

structure Lit where
  x : List ℤ
  y : List ℤ
  d : List ℤ

def Lit.val (a : Lit) : V := ⟨Poly.coeffs a.x,Poly.coeffs a.y,Poly.coeffs a.d⟩

instance : Add V where
  add a b := ⟨a.x*b.d + b.x*a.d,a.y*b.d + b.y*a.d,a.d*b.d⟩
instance : Neg V where neg a := ⟨-a.x,-a.y,a.d⟩
instance : Sub V where sub a b := a + -b

def cross (a b : V) := a.x*b.y - a.y*b.x
def signCross (a b : V) := cross a b * (a.d*b.d)
def signY (a : V) := a.y * a.d
def area (a b c : V) := cross (b-a) (c-a)

def intersect (x y u v : V) : V :=
  let h := cross (x-y) v
  let e := cross u v
  ⟨h*u.x-e*y.d*x.x,h*u.y-e*y.d*x.y,x.d*y.d*e⟩

def reduces (a b : V) (q : List ℤ) :=
  let r := Poly.coeffs q
  (b.d - a.d*r).vanishes && (b.x - a.x*r).vanishes && (b.y-a.y*r).vanishes

variable {a b c u v : V} {t : ℝ} {A B C U W : ℂ}

theorem At.neg (ha : a.At t A) : (-a).At t (-A) := by
  obtain ⟨d,hd,he,hx,hy⟩ := ha
  refine ⟨d,hd,he,?_,?_⟩
  · rw [Complex.neg_re,mul_neg]; exact hx.neg
  rw [Complex.neg_im,mul_neg]; exact hy.neg

theorem At.add (ha : a.At t A) (hb : b.At t B) : (a+b).At t (A+B) := by
  obtain ⟨d,hd,he,hx,hy⟩ := ha
  obtain ⟨e,hd',he',hx',hy'⟩ := hb
  refine ⟨_,hd.mul hd',mul_ne_zero he he',?_,?_⟩
  · rw [Complex.add_re,show d*e*(A.re+B.re)=d*A.re*e+e*B.re*d by ring]
    exact (hx.mul hd').add (hx'.mul hd)
  rw [Complex.add_im,show d*e*(A.im+B.im)=d*A.im*e+e*B.im*d by ring]
  exact (hy.mul hd').add (hy'.mul hd)

theorem At.sub (ha : a.At t A) (hb : b.At t B) : (a-b).At t (A-B) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem At.detEq (ha : a.At t A) (hb : b.At t B) (he : det A B = 0) :
    (a.cross b).At t 0 := by
  obtain ⟨d,_,_,hx,hy⟩ := ha
  obtain ⟨e,_,_,hx',hy'⟩ := hb
  have h := (hx.mul hy').sub (hy.mul hx')
  rw [show d*A.re*(e*B.im)-d*A.im*(e*B.re) = d*e*det A B by unfold det;ring,he,mul_zero] at h
  exact h

theorem At.detPos (ha : a.At t A) (hb : b.At t B) (he : 0 < det A B) :
    (a.signCross b).Pos t := by
  obtain ⟨d,hd,hn,hx,hy⟩ := ha
  obtain ⟨e,hd',hn',hx',hy'⟩ := hb
  refine ⟨_,((hx.mul hy').sub (hy.mul hx')).mul (hd.mul hd'),?_⟩
  rw [show (d*A.re*(e*B.im)-d*A.im*(e*B.re))*(d*e) = (d*e)^2*det A B by unfold det;ring]
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hn hn')) he

theorem At.yPos (ha : a.At t A) (he : 0 < A.im) : a.signY.Pos t := by
  obtain ⟨d,hd,hn,_,hy⟩ := ha
  refine ⟨_,hy.mul hd,?_⟩
  rw [show d*A.im*d=d^2*A.im by ring]
  exact mul_pos (sq_pos_of_ne_zero hn) he

theorem At.zeroDet (ha : a.At t A) (hb : b.At t B) (hc : (a.cross b).vanishes = true) :
    det A B = 0 := by
  obtain ⟨d,_,hn,hx,hy⟩ := ha
  obtain ⟨e,_,hn',hx',hy'⟩ := hb
  have h := ((hx.mul hy').sub (hy.mul hx')).vanish hc
  apply mul_left_cancel₀ (mul_ne_zero hn hn')
  rw [mul_zero]
  unfold det
  linear_combination h

theorem At.zeroArea (ha : a.At t A) (hb : b.At t B) (hc : c.At t C)
    (h : (area a b c).vanishes = true) : turn A B C = 0 :=
  (hb.sub ha).zeroDet (hc.sub ha) h

theorem At.denom (ha : a.At t A) : a.d.Ne t := by
  obtain ⟨d,hd,he,_⟩ := ha
  exact ⟨d,hd,he⟩

theorem At.reduce (ha : a.At t A) (w : Lit) (q : List ℤ)
    (ok : w.val.reduces a q = true) : w.val.At t A := by
  obtain ⟨d,hd,he,hx,hy⟩ := ha
  obtain ⟨e,hd'⟩ := Poly.atCoeffs t w.d
  obtain ⟨x,hx'⟩ := Poly.atCoeffs t w.x
  obtain ⟨y,hy'⟩ := Poly.atCoeffs t w.y
  obtain ⟨k,hk⟩ := Poly.atCoeffs t q
  simp only [reduces,Bool.and_eq_true] at ok
  have hm := hd.same (hd'.mul hk) ok.1.1
  have hh : k ≠ 0 := fun hh => he (by rw [hm,hh,mul_zero])
  refine ⟨_,hd',fun h => he (by rw [hm,h,zero_mul]),?_,?_⟩
  · have h := hx.same (hx'.mul hk) ok.1.2
    rw [hm,mul_right_comm] at h
    rwa [mul_right_cancel₀ hh h]
  have h := hy.same (hy'.mul hk) ok.2
  rw [hm,mul_right_comm] at h
  rwa [mul_right_cancel₀ hh h]

end V

namespace V

variable {a b u v : V} {t : ℝ} {A B U W : ℂ}

theorem At.intersect (ha : a.At t A) (hb : b.At t B) (hu : u.At t U)
    (hw : v.At t W) (he : det U W ≠ 0) :
    (V.intersect a b u v).At t ((det (A-B) W / det U W) • U - A) := by
  obtain ⟨d,hd,hn,hx,hy⟩ := ha
  obtain ⟨e,hd',hn',hx',hy'⟩ := hb
  obtain ⟨f,hf,hf',hu,hv⟩ := hu
  obtain ⟨g,hg,hg',hw,hz⟩ := hw
  have hh := (((hx.mul hd').add (hx'.neg.mul hd)).mul hz).sub
    (((hy.mul hd').add (hy'.neg.mul hd)).mul hw)
  have hk := (hu.mul hz).sub (hv.mul hw)
  rw [show (d*A.re*e+-(e*B.re)*d)*(g*W.im)-(d*A.im*e+-(e*B.im)*d)*(g*W.re) =
    d*e*g*det (A-B) W by rw [det,Complex.sub_re,Complex.sub_im]; ring] at hh
  rw [show f*U.re*(g*W.im)-f*U.im*(g*W.re) = f*g*det U W by unfold det;ring] at hk
  have hn'' := mul_ne_zero (mul_ne_zero hf' hg') he
  refine ⟨_,(hd.mul hd').mul hk,mul_ne_zero (mul_ne_zero hn hn') hn'',?_,?_⟩
  · rw [Complex.sub_re,Complex.smul_re,smul_eq_mul]
    convert (hh.mul hu).sub ((hk.mul hd').mul hx) using 1
    all_goals first | rfl | field_simp
  rw [Complex.sub_im,Complex.smul_im,smul_eq_mul]
  convert (hh.mul hv).sub ((hk.mul hd').mul hy) using 1
  all_goals first | rfl | field_simp

end V

end Cert

end Directions.Critical
