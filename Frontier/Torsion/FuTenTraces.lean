/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenEight
public import Lift30.Torsion.FuTag

/-!
# Four odd-order matches determine three unordered product pairs
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six
namespace Ten

variable {m : ℕ} {F : Form} {a b c d e f g h : ℂ}

/-- A quadruple of odd-order roots with prescribed product. -/
structure Quad (m : ℕ) (a b c d : ℂ) : Prop where
  left : a^m=1
  next : b^m=1
  third : c^m=1
  last : d^m=1
  prod : a*b*c*d=1

structure Separate (a b c d : ℂ) : Prop where
  ab : a≠b
  ac : a≠c
  ad : a≠d
  bc : b≠c
  bd : b≠d
  cd : c≠d

theorem trace_affine {A B C D E H : ℂ} {σ : ℂ ≃+* ℂ}
    (h₁ : A≠B) (h₂ : B≠C) (h₃ : A≠C) (h₄ : D≠E)
    (h : (A-C)*(D-E)=(D-H)*(A-B))
    (ha : σ A=A^2-2) (hb : σ B=B^2-2) (hc : σ C=C^2-2)
    (hd : σ D=D^2-2) (he : σ E=E^2-2) (hh : σ H=H^2-2) :
    D=A ∧ E=B ∧ H=C := by
  let u := (D-E)/(A-B)
  let v := D-u*A
  have hu : u≠0 := div_ne_zero (sub_ne_zero.mpr h₄) (sub_ne_zero.mpr h₁)
  have hu' : u*(A-B)=D-E := div_mul_cancel₀ _ (sub_ne_zero.mpr h₁)
  have da : D=u*A+v := by unfold v;ring
  have eb : E=u*B+v := by linear_combination da+hu'
  have hc' : u*(A-C)=D-H := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h₁)
    rw [mul_right_comm,hu',mul_comm (D-E),h]
  have hc'' : H=u*C+v := by linear_combination da+hc'
  have line {R S : ℂ} (hr : σ R=R^2-2) (hs : σ S=S^2-2) (eqn : S=u*R+v) :
      (u^2-σ u)*R^2+2*u*v*R+v^2-2+2*σ u-σ v=0 := by
    rw [eqn,map_add,map_mul,hr] at hs
    linear_combination -hs
  have la := line ha hd da
  have lb := line hb he eb
  have lc := line hc hh hc''
  have lab : (u^2-σ u)*(A+B)+2*u*v=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₁)
    linear_combination la-lb
  have lbc : (u^2-σ u)*(B+C)+2*u*v=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₂)
    linear_combination lb-lc
  have hl : u^2=σ u := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₃)
    linear_combination lab-lbc
  have hv : v=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ)≠0) hu)
    linear_combination lab-(A+B)*hl
  have hh' : u=1 := by
    apply σ.injective
    rw [hv,map_zero] at la
    rw [map_one]
    linear_combination (la-A^2*hl)/2
  simp only [hh',hv,one_mul,add_zero] at da eb hc''
  exact ⟨da,eb,hc''⟩

theorem Quad.double (q : Quad m a b c d) {σ : ℂ ≃+* ℂ} (hs : Shift m σ) :
    σ (a*b+c*d)=(a*b+c*d)^2-2 := by
  rw [map_add,map_mul,map_mul,hs _ q.left,hs _ q.next,hs _ q.third,hs _ q.last]
  linear_combination -2*q.prod

theorem Quad.ac (q : Quad m a b c d) : Quad m a c b d :=
  ⟨q.left,q.third,q.next,q.last,by linear_combination q.prod⟩

theorem Quad.ad (q : Quad m a b c d) : Quad m a d b c :=
  ⟨q.left,q.last,q.next,q.third,by linear_combination q.prod⟩

theorem Quad.choose (q : Quad m a b c d) (r : Quad m e f g h)
    (he : e*f+g*h=a*b+c*d) : e*f=a*b ∨ e*f=c*d := by
  apply or_iff_not_imp_left.mpr
  intro ne
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination e*f*he+q.prod-r.prod

theorem trace_triple (hm : Odd m) (hf : F.Proper)
    (x : Quad m a b c d) (y : Quad m e f g h)
    (hx : Separate a b c d) (hy : Separate e f g h)
    (ha : F.Holds a e) (hb : F.Holds b f) (hc : F.Holds c g) (hd : F.Holds d h) :
    (e*f=a*b ∨ e*f=c*d) ∧ (e*g=a*c ∨ e*g=b*d) ∧ (e*h=a*d ∨ e*h=b*c) := by
  obtain ⟨σ,hσ⟩ := powers (positive hm) (Nat.coprime_two_left.mpr hm)
  have diff {a b c d : ℂ} (ha : a≠d) (hb : b≠c) : a*b+c*d≠a*c+b*d := by
    intro eq
    apply mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
    linear_combination eq
  have h₁ : a*b+c*d≠a*c+b*d := diff hx.ad hx.bc
  have h₂ : a*c+b*d≠a*d+b*c := by rw [mul_comm b d,mul_comm b c]; exact diff hx.ab hx.cd
  have h₃ : a*b+c*d≠a*d+b*c := by rw [mul_comm c d]; exact diff hx.ac hx.bd
  have h₄ : e*f+g*h≠e*g+f*h := diff hy.ad hy.bc
  have eq := Packing.cross hf ha hb hc hd
  have h₅ : (a*b+c*d-(a*d+b*c))*(e*f+g*h-(e*g+f*h))=
      (e*f+g*h-(e*h+f*g))*(a*b+c*d-(a*c+b*d)) := by linear_combination eq
  obtain ⟨he,hf',hg⟩ := trace_affine h₁ h₂ h₃ h₄ h₅ (x.double hσ) (x.ac.double hσ)
    (x.ad.double hσ) (y.double hσ) (y.ac.double hσ) (y.ad.double hσ)
  exact ⟨x.choose y he,x.ac.choose y.ac hf',x.ad.choose y.ad hg⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
