/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTriples

/-!
# The degree-six trace polynomial of an inverse-symmetric vanishing sum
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

variable {a b c d e f A B C p q u v : ℂ} {σ : ℂ ≃+* ℂ}

def sext (a b c d e f y : ℂ) : ℂ :=
  (y-a)*(y-b)*(y-c)*((y-d)*(y-e)*(y-f))

def triple (y : ℂ) : ℂ := y^3-3*y

theorem sext_shape (hs : a+b+c+d+e+f=0) :
    ∃ p q u v w : ℂ, ∀ y : ℂ,
      sext a b c d e f y=y^6+p*y^4+q*y^3+u*y^2+v*y+w := by
  let r := a+b+c
  let s := a*b+a*c+b*c
  let t := a*b*c
  let R := d+e+f
  let S := d*e+d*f+e*f
  let T := d*e*f
  refine ⟨s+S+r*R,-(t+T+r*S+s*R),s*S+r*T+t*R,-(s*T+t*S),t*T,fun y => ?_⟩
  have h : sext a b c d e f y=(y^3-r*y^2+s*y-t)*(y^3-R*y^2+S*y-T) := by
    unfold sext r s t R S T
    apply congrArg₂ (·*·) <;> ring
  rw [h]
  have hr : r+R=0 := by unfold r R;linear_combination hs
  linear_combination -y^5*hr

theorem paired (a b c d e f y : ℂ) :
    sext a b c d e f y*sext a b c d e f (-y)=
      sext (a^2-2) (b^2-2) (c^2-2) (d^2-2) (e^2-2) (f^2-2) (y^2-2) := by
  have he (w : ℂ) : (-y-w)= -(y+w) := by ring
  have ht (w : ℂ) : y^2-2-(w^2-2)=(y-w)*(y+w) := by ring
  simp only [sext,ht,he,neg_neg,neg_mul,mul_neg]
  ac_rfl

theorem double_sext (ha : σ a=a^2-2) (hb : σ b=b^2-2) (hc : σ c=c^2-2)
    (hd : σ d=d^2-2) (he : σ e=e^2-2) (hf : σ f=f^2-2)
    {P Q : ℂ → ℂ} (h : ∀ y, sext a b c d e f y=P y)
    (hp : ∀ y, σ (P y)=Q (σ y)) (y : ℂ) :
    P y*P (-y)=Q (y^2-2) := by
  have hv := hp (σ.symm (y^2-2))
  rw [σ.apply_symm_apply,←h] at hv
  simp only [sext,map_mul,map_sub,σ.apply_symm_apply,ha,hb,hc,hd,he,hf] at hv
  rw [←h,←h,paired]
  exact hv

theorem trace_leads {w : ℂ}
    (h : ∀ y : ℂ, (y^6+p*y^4+q*y^3+u*y^2+v*y+w)*
      ((-y)^6+p*(-y)^4+q*(-y)^3+u*(-y)^2+v*(-y)+w)=
      (y^2-2)^6+σ p*(y^2-2)^4+σ q*(y^2-2)^3+σ u*(y^2-2)^2+σ v*(y^2-2)+σ w) :
    p= -6 ∧ u=9 := by
  have hp : p= -6 := by
    linear_combination (-126*h 0+210*h 1-120*h 2+45*h 3-10*h 4+h 5)/3628800
  have hu : p^2+2*u=60+σ p := by
    linear_combination (231*h 0-378*h 1+204*h 2-69*h 3+13*h 4-h 5)/60480
  rw [hp,map_neg,map_ofNat] at hu
  exact ⟨hp,by linear_combination hu/2⟩

theorem trace_shape (ha : σ a=a^2-2) (hb : σ b=b^2-2) (hc : σ c=c^2-2)
    (hd : σ d=d^2-2) (he : σ e=e^2-2) (hf : σ f=f^2-2) (hs : a+b+c+d+e+f=0) :
    ∃ A B C : ℂ, ∀ y, sext a b c d e f y=(triple y)^2-A*triple y-C*y+B := by
  obtain ⟨p,q,u,v,w,h⟩ := sext_shape hs
  obtain ⟨hp,hu⟩ := trace_leads (σ:=σ) (p:=p) (q:=q) (u:=u) (v:=v) (w:=w)
    (double_sext (Q:=fun y => y^6+σ p*y^4+σ q*y^3+σ u*y^2+σ v*y+σ w)
      ha hb hc hd he hf h (fun y => by simp only [map_add,map_mul,map_pow]))
  refine ⟨-q,w,-3*q-v,fun y => ?_⟩
  rw [h,hp,hu]
  unfold triple
  ring

theorem trace_rule
    (h : ∀ y : ℂ, ((triple y)^2-A*triple y-C*y+B)*
      ((triple (-y))^2-A*triple (-y)-C*(-y)+B)=
      (triple (y^2-2))^2-σ A*triple (y^2-2)-σ C*(y^2-2)+σ B) :
    C=0 ∨ A=0 ∧ B= -2 ∧ C=1 := by
  unfold triple at h
  have ha : σ A=A^2-2*B-4 := by
    linear_combination (-10*h 0+15*h 1-6*h 2+h 3)/360
  have hac : A*C=0 := by
    linear_combination -(28*h 0-39*h 1+12*h 2-h 3)/144-3*ha
  have hc : σ C=C^2 := by
    linear_combination (-245*h 0+270*h 1-27*h 2+2*h 3)/180-9*ha-6*hac
  have hb : B^2=4+2*σ A+2*σ C+σ B := by linear_combination h 0
  rcases mul_eq_zero.mp hac with rfl|h'
  · right
    rw [map_zero] at ha hb
    have hB : B= -2 := by linear_combination ha/2
    rw [hB,map_neg,map_ofNat] at hb
    refine ⟨rfl,hB,σ.injective ?_⟩
    rw [map_one]
    linear_combination -hb/2
  exact Or.inl h'

theorem trace_polynomial (ha : σ a=a^2-2) (hb : σ b=b^2-2) (hc : σ c=c^2-2)
    (hd : σ d=d^2-2) (he : σ e=e^2-2) (hf : σ f=f^2-2) (hs : a+b+c+d+e+f=0) :
    (∃ A B : ℂ, ∀ y, sext a b c d e f y=(triple y)^2-A*triple y+B) ∨
    (∀ y, sext a b c d e f y=(triple y)^2-y-2) := by
  obtain ⟨A,B,C,h⟩ := trace_shape ha hb hc hd he hf hs
  have ht := double_sext (Q:=fun y => (triple y)^2-σ A*triple y-σ C*y+σ B)
    ha hb hc hd he hf h (fun y => by simp only [triple,map_add,map_mul,map_pow,map_sub,map_ofNat])
  rcases trace_rule (σ:=σ) ht with rfl|⟨rfl,rfl,rfl⟩
  · exact Or.inl ⟨A,B,by simpa using h⟩
  exact Or.inr (by simpa [sub_eq_add_neg] using h)

end Panel
end Fu

end Directions.BandGap.Lift
