/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTripleFactor

/-!
# Relations between the two missing roots in a column
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate

variable {U V A : Finset ℂ} {z w s t : ℂ} {F G : Form} {m : ℕ}
open Polynomial

theorem Fourth.transformed (q : Fourth F G s t U z) (hf : F.Proper)
    (he : F.Holds z w) : (G.scale s t).Holds (z^2) (w^2) := by
  have h := q.factor z
  rw [sub_self,zero_mul,mul_zero] at h
  simp only [quartic,eval_sub,eval_mul,eval_X,eval_add,eval_C,eval_pow] at h
  have hn := pow_ne_zero 2 (hf.den he)
  unfold Form.Holds at he ⊢
  rw [←he,mul_pow,sub_eq_zero,mul_left_comm ((G.scale s t).a*z^2+(G.scale s t).b)] at h
  exact ((mul_right_inj' hn).mp h).symm

theorem third_term_extra (h : U.card=3) (z : ℂ) :
    (2-z)*(∏ x∈U,(2-x))-(-2-z)*(∏ x∈U,(-2-x))-
    2*((1-z)*(∏ x∈U,(1-x)))+2*((-1-z)*(∏ x∈U,(-1-x)))=
      -12*(z+∑ x∈U,x) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := card_eq_three.mp h
  simp [ha,hb,hc]
  ring

theorem Fourth.opposite (q : Fourth F G s t U z) (p : Fourth F G (-s) t V w) :
    z+(∑ x∈U,x)=w+∑ x∈V,x ∧ z*(∏ x∈U,x)=-(w*∏ x∈V,x) := by
  have hh (u : ℂ) :
      head F G s t*((u-z)*(∏ x∈U,(u-x))-(u-w)*∏ x∈V,(u-x)) =
      2*((F.a*u+F.b)^2*G.d-G.b*t*(F.c*u+F.d)^2) := by
    have hx := q.factor u
    have hy := p.factor u
    simp only [quartic,eval_sub,eval_mul,eval_X,eval_add,eval_pow,eval_C,head,Form.scale] at hx hy
    unfold head
    linear_combination -hx-hy
  constructor
  · apply mul_left_cancel₀ q.lead
    linear_combination (head F G s t*(third_term_extra q.card z-third_term_extra p.card w)-
      hh 2+hh (-2)+2*hh 1-2*hh (-1))/12
  apply mul_left_cancel₀ q.lead
  rw [←q.prod,p.prod,show head F G (-s) t=-head F G s t by simp [head],neg_mul,mul_neg]

theorem Chart.fourth_distinct (d : Chart A id (value F) m F G) (ha : 2<A.card)
    (hs : Sign s) (q : Fourth F G s t U z) (p : Fourth F G (-s) t V w) : z≠w := by
  intro e
  subst w
  have hh : 0<2*m := by obtain ⟨k,hk⟩ := d.odd;omega
  have he := d.toSample.defined hh ha q.unit
  have h := q.transformed d.proper he
  have h' := p.transformed d.proper he
  rw [Form.scale_iff] at h h'
  exact sign_distinct hs (mul_right_cancel₀ (pow_ne_zero _ (unit_ne q.unit)) (d.moved.inject h' h))

theorem seven_extra (hm : Odd m) (hs : Sign s) (hz : z^m=s) (hw : w^m=s)
    (hne : z≠w) (hu : ∀ x∈U,x^m=s) (hv : ∀ x∈V,x^m= -s)
    (hc : U.card=3) (hd : V.card=3) (he : z+(∑ x∈U,x)=w+∑ x∈V,x) :
    w∈U ∨ -w∈V := by
  have hn : w≠0 := by
    intro e
    have hp : 0<m := by obtain ⟨k,hk⟩ := hm;omega
    exact hs.ne (hw.symm.trans (by rw [e,zero_pow hp.ne']))
  have hz' : (z/w)^m=1 := by rw [div_pow,hz,hw,div_self hs.ne]
  have hu' (x) (hx : x∈U) : (x/w)^m=1 := by rw [div_pow,hu _ hx,hw,div_self hs.ne]
  have hv' (x) (hx : x∈V) : ((-x)/w)^m=1 := by
    rw [div_pow,hm.neg_pow,hv _ hx,hw,neg_neg,div_self hs.ne]
  have he' : (∑ x∈U,x/w)+z/w+(∑ x∈V,(-x)/w)=1 := by
    rw [←sum_div,←sum_div,sum_neg_distrib,←add_div,←add_div,add_comm _ z,he,
      add_neg_cancel_right,div_self hn]
  obtain ⟨a,b,c,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp hc
  obtain ⟨d,e,f,h₄,h₅,h₆,rfl⟩ := card_eq_three.mp hd
  have ht := seven_odd hm (hu' a (by simp)) (hu' b (by simp)) (hu' c (by simp)) hz'
    (hv' d (by simp)) (hv' e (by simp)) (hv' f (by simp))
    (by simpa [h₁,h₂,h₃,h₄,h₅,h₆,add_assoc] using he')
  simp only [div_eq_one_iff_eq hn,hne,false_or] at ht
  simp only [mem_insert,mem_singleton]
  rcases ht with h|h|h|h|h|h <;> rw [←h] <;> simp

end Fu

end Directions.BandGap.Lift
