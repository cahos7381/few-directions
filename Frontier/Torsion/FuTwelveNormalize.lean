/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveCanonical

/-!
# Normalizing a four plus two column inside the given order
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

variable {m : ℕ} {U : Finset ℂ} {p q s t : ℂ} {F : Form}

theorem sign_square (hs : Sign s) : s^2=1 := by rcases hs with rfl|rfl <;> norm_num

theorem sign_power (hs : Sign s) (hm : Odd m) : s^m=s := by
  rcases hs with rfl|rfl
  · exact one_pow _
  rw [hm.neg_pow,one_pow]

theorem normal_scale (hm : Odd m) (hs : Sign s) (hu : ∀ x∈U,x^m=s) (hc : U.card=4)
    (hp : p^m= -s) (hq : q^m= -s) :
    ∃ u, u^m=s ∧ u^2*(∏ x∈U,x)=p*q := by
  let D := ∏ x∈U,x
  have hd : D^m=1 := by
    unfold D
    rw [←prod_pow,prod_congr rfl hu,prod_const,hc,show 4=2*2 by decide,pow_mul,sign_square hs,one_pow]
  let z := p*q/D
  have hz : z^m=1 := by
    unfold z
    rw [div_pow,mul_pow,hp,hq,hd,div_one,neg_mul_neg,←sq,sign_square hs]
  obtain ⟨k,hk⟩ := (show ∃ k,m=2*k+1 from hm)
  refine ⟨s*z^(k+1),?_,?_⟩
  · rw [mul_pow,sign_power hs hm,←pow_mul,mul_comm (k+1),pow_mul,hz,one_pow,mul_one]
  rw [mul_pow,sign_square hs,one_mul,←pow_mul,show (k+1)*2=m+1 by omega,pow_succ,hz,one_mul]
  exact div_mul_cancel₀ _ (unit_ne (root_unit (positive hm) hd))

theorem normalized (hm : Odd m) (hf : F.Proper) (hg : F.Mixed) (ha : Alone (2*m) F)
    (hs : Sign s) (ht : Sign t) (hc : (squareCell m F s t).card=4)
    (hd : (squareCell m F (-s) t).card=2) :
    ∃ G U e f, Nonempty (Relation (2*m) F G) ∧ Column m G U e f := by
  let U := squareCell m F s t
  let V := squareCell m F (-s) t
  obtain ⟨p,q,hne,he⟩ := card_eq_two.mp hd
  have hp : p∈V := by unfold V;rw [he];simp
  have hq : q∈V := by unfold V;rw [he];simp
  have hu (x) (hx : x∈U) : x^m=s := (mem_cell.mp hx).2.1
  obtain ⟨u,hpow,hprod⟩ := normal_scale hm hs hu hc (p:=p) (q:=q)
    (mem_cell.mp hp).2.1 (mem_cell.mp hq).2.1
  have hh : 0<2*m := Nat.mul_pos (by decide) (positive hm)
  have h₁ : u^(2*m)=1 := by rw [mul_comm,pow_mul,hpow,sign_square hs]
  have h₂ : t^(2*m)=1 := by rw [mul_comm,pow_mul,sign_power ht hm,sign_square ht]
  have hn := unit_ne (root_unit hh h₁)
  let G := F.scale u⁻¹ t⁻¹
  have hr : Relation (2*m) F G :=
    Relation.scale hh (by rw [inv_pow,h₁,inv_one]) (by rw [inv_pow,h₂,inv_one])
  have hv (x) (hx : x∈V) : (-(u*x))^m=1 := by
    have : x^m= -s := (mem_cell.mp hx).2.1
    rw [hm.neg_pow,mul_pow,hpow,this,mul_neg,neg_neg,←sq,sign_square hs]
  have hj : Function.Injective (u*·) := mul_right_injective₀ hn
  have hl := scale_proper hf (inv_ne_zero hn) (inv_ne_zero ht.ne)
  have hgraph (x) (hx : x∈dom F (2*m)) (hy : (value F x)^m=t) :
      ∃ y,y^m=1 ∧ G.Holds (u*x) y := by
    refine ⟨t*value F x,by rw [mul_pow,sign_power ht hm,hy,←sq,sign_square ht],?_⟩
    rw [show G=_ from rfl,Form.scale_iff,inv_mul_cancel_left₀ hn,inv_mul_cancel_left₀ ht.ne]
    exact (graph_sample hf hg).holds x hx
  refine ⟨G,U.image (u*·),-(u*p),-(u*q),⟨hr⟩,hm,(card_image_of_injective _ hj).trans hc,?_,
    hv _ hp,hv _ hq,fun h => hne (hj (neg_injective h)),?_,hl,
    scale_mixed hg (inv_ne_zero hn) (inv_ne_zero ht.ne),?_,?_,
    (alone_iff hl hh).mp ((hr.symm hh).alone hh ha)⟩
  · intro x hx
    obtain ⟨a,h,rfl⟩ := mem_image.mp hx
    rw [mul_pow,hpow,hu a h,←sq,sign_square hs]
  · rw [prod_image hj.injOn,prod_mul_distrib,prod_const,show U.card=4 from hc,neg_mul_neg]
    linear_combination u^2*hprod
  · intro x hx
    obtain ⟨a,h,rfl⟩ := mem_image.mp hx
    exact hgraph a (mem_cell.mp h).1 (mem_cell.mp h).2.2
  intro x hx
  rcases hx with rfl|rfl
  · rw [neg_neg]
    exact hgraph p (mem_cell.mp hp).1 (mem_cell.mp hp).2.2
  rw [neg_neg]
  exact hgraph q (mem_cell.mp hq).1 (mem_cell.mp hq).2.2

theorem canonical_twice (hm : Odd m) (hf : F.Proper) (hg : F.Mixed)
    (hc : 11≤(dom F (2*m)).card) (ha : Alone (2*m) F) :
    30∣2*m ∧ ∃ w, IsPrimitiveRoot w 60 ∧ Nonempty (Relation (2*m) F (TwelvePanel.exampleMap w)) := by
  obtain ⟨s,t,hs,ht,hu,hv⟩ := choose_column hm hf hg hc ha
  obtain ⟨G,U,e,f,⟨r⟩,d⟩ := normalized hm hf hg ha hs ht hu hv
  rw [r.card (Nat.mul_pos (by decide) d.pos)] at hc
  obtain ⟨hd,w,hw,⟨q⟩⟩ := d.canonical hc
  exact ⟨hd,w,hw,⟨r.trans q (Nat.mul_pos (by decide) d.pos)⟩⟩

end Panel
end Fu

end Directions.BandGap.Lift
