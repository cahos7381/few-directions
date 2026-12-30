/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Integral

/-!
# The incompatibility of two mixed pairs with a negative pair at even half-order
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace EvenStep
variable {a b c d e f A B C T Z : ℂ}

theorem mixed_negatives {b' d' : ℂ} (ha : a+b=A) (hb : c+d=A)
    (ha' : a+b'=B) (hb' : c+d'=B)
    (hc : b'*b=1) (hd : d'*d=1) (hn : b≠d) :
    b*d= -1 ∧ a+c=A+B ∧ b+d=A-B ∧ a*c=A*B-1 := by
  have h : b*d= -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination b*d*(ha-hb-ha'+hb') + d*hc-b*hd
  have h' : b'= -d := by
    apply mul_right_cancel₀ (show b≠0 by intro e;rw [e] at hc;norm_num at hc)
    linear_combination hc+h
  have h'' : d'= -b := by
    apply mul_right_cancel₀ (show d≠0 by intro e;rw [e] at hd;norm_num at hd)
    linear_combination hd+h
  refine ⟨h,?_,?_,?_⟩
  · linear_combination ha+hb'-h''
  · linear_combination ha-ha'+h'
  linear_combination c*(ha'-h')+(B+d)*hb+d*(ha'-h'-ha)+h

theorem neg_product (ha : value v+value w=A) (hb : value (-v)+value (-w)=B)
    (hv : v≠1) (hv' : v≠ -1) (hw : w≠1) (hw' : w≠ -1) :
    B*(value v*value w)=A := by
  linear_combination value w * negative hv hv' + value v * negative hw hw' -
    value v * value w * hb + ha

theorem shape_quadratic (h : a*c=A*B-1)
    (ha : (a-c)^2= -4) (hb : (a*c+1)^2+(a+c)^2=0) :
    (A*B)^2+4*(A*B)-8=0 := by
  linear_combination hb-ha-(a*c+1+A*B+4)*h

theorem impossible (hh : 0<h) (hA : A≠0) (hB : B≠0)
    (hx : x∈roots h) (hz : z∈roots h) (hy : y∈roots h) (hv : v∈roots h) (hw : w∈roots h)
    (hvn : -v∈roots h) (hwn : -w∈roots h)
    (hx' : x≠1) (hz' : z≠1) (hy' : y≠1) (ht' : t≠1) (hv' : v≠1) (hw' : w≠1)
    (hy₁ : y≠ -1) (ht₁ : t≠ -1) (hv₁ : v≠ -1) (hw₁ : w≠ -1)
    (hyt : y≠t) (hvw : v≠w)
    (h₁ : value x+value y=A) (h₂ : value z+value t=A) (h₃ : value v+value w=A)
    (h₄ : value x+value (-y)=B) (h₅ : value z+value (-t)=B)
    (h₆ : value (-v)+value (-w)=B) : False := by
  have hn := mt (inject hy' ht') hyt
  obtain ⟨hprod,hpos,hneg,ht⟩ := mixed_negatives h₁ h₂ h₄ h₅ (negative hy' hy₁)
    (negative ht' ht₁) hn
  have hs := neg_product h₃ h₆ hv' hv₁ hw' hw₁
  by_cases hu : value x+value z=0
  · have hg : value v*value w= -1 := by
      apply mul_left_cancel₀ hB
      linear_combination hs-hpos+hu
    exact exclude_double hh hy hv hy' hv' hw' hprod hg
      (by linear_combination hneg+2*h₃*(-1)+hpos-hu) (mt (inject hv' hw') hvw)
  have hne : value x*value z≠ -1 := by
    intro he
    exact mul_ne_zero hA hB (by linear_combination he-ht)
  obtain ⟨hδ,hβ⟩ := quarter_angle hh hx hz hy hx' hz' hy' hy₁ hprod (h₁.trans h₂.symm) hn hu hne
  have ht' := shape_quadratic ht hδ hβ
  apply real_product hh hv hw hvn hwn h₆.symm ht'
  linear_combination (value v+value w+A)*B^2*h₃ - 4*B*hs + ht'

end EvenStep

end Cotangent
