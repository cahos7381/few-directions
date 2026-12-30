/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenReflect

/-!
# Straightening an arbitrary full sign cell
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

variable {m : ℕ} {F : Form} {a b c d e f g h s t w : ℂ}

theorem fourth_phase (hm : Odd m) (hw : w^m=1) : ∃ u : ℂ, u^m=1 ∧ u^4=w := by
  obtain ⟨k,hk⟩ := (show ∃ k,m=2*k+1 from hm)
  have twice {v : ℂ} (h : v^m=1) : (v^(k+1))^m=1 ∧ (v^(k+1))^2=v :=
    ⟨by rw [←pow_mul,mul_comm,pow_mul,h,one_pow],
     by rw [←pow_mul,show (k+1)*2=m+1 by omega,pow_succ,h,one_mul]⟩
  exact ⟨_,(twice (twice hw).1).1,
    by rw [show 4=2*2 by decide,pow_mul,(twice (twice hw).1).2,(twice hw).2]⟩

theorem rotate_quad (hm : Odd m) (hs : Sign s)
    (ha : a^m=s) (hb : b^m=s) (hc : c^m=s) (hd : d^m=s) :
    ∃ u : ℂ, u^m=s ∧ Quad m (u*a) (u*b) (u*c) (u*d) := by
  have hp : (a*b*c*d)^m=1 := by
    rw [mul_pow,mul_pow,mul_pow,ha,hb,hc,hd,←sq,sign_square hs,one_mul,←sq,sign_square hs]
  obtain ⟨v,hv,hv'⟩ := fourth_phase hm (show (a*b*c*d)⁻¹^m=1 by rw [inv_pow,hp,inv_one])
  have hu : (s*v)^m=s := by rw [mul_pow,sign_power hs hm,hv,mul_one]
  have he {x : ℂ} (h : x^m=s) : (s*v*x)^m=1 := by rw [mul_pow,hu,h,←sq,sign_square hs]
  refine ⟨s*v,hu,he ha,he hb,he hc,he hd,?_⟩
  calc
    _ = (s^2)^2*v^4*(a*b*c*d) := by ring
    _ = 1 := by rw [sign_square hs,one_pow,one_mul,hv',inv_mul_cancel₀ (unit_ne (root_unit (positive hm) hp))]

theorem Separate.rotate (h : Separate a b c d) (hw : w≠0) :
    Separate (w*a) (w*b) (w*c) (w*d) := by
  have f := mul_right_injective₀ hw
  exact ⟨mt (@f a b) h.ab,mt (@f a c) h.ac,mt (@f a d) h.ad,
    mt (@f b c) h.bc,mt (@f b d) h.bd,mt (@f c d) h.cd⟩

theorem ready_of_four (hm : Odd m) (hf : F.Proper) (hg : F.Mixed)
    (hs : Sign s) (ht : Sign t) (hc : (squareCell m F s t).card=4) :
    ∃ p, Ready m p ∧ Nonempty (Relation (2*m) F (chord p)) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hu⟩ := card_eq_four.mp hc
  have hx : Separate a b c d := ⟨hab,hac,had,hbc,hbd,hcd⟩
  have entry (x) (h : x∈({a,b,c,d} : Finset ℂ)) :
      x^m=s ∧ (value F x)^m=t ∧ F.Holds x (value F x) := by
    rw [←hu] at h
    have h' := mem_cell.mp h
    exact ⟨h'.2.1,h'.2.2,(graph_sample hf hg).holds _ h'.1⟩
  obtain ⟨hia,hoa,hea⟩ := entry a (by simp)
  obtain ⟨hib,hob,heb⟩ := entry b (by simp)
  obtain ⟨hic,hoc,hec⟩ := entry c (by simp)
  obtain ⟨hid,hod,hed⟩ := entry d (by simp)
  have neq {u v : ℂ} (h : u≠v) (h₁ : F.Holds u (value F u)) (h₂ : F.Holds v (value F v)) :
      value F u≠value F v := fun he => h (hf.inject h₁ (by rw [he];exact h₂))
  have hy : Separate (value F a) (value F b) (value F c) (value F d) :=
    ⟨neq hab hea heb,neq hac hea hec,neq had hea hed,
      neq hbc heb hec,neq hbd heb hed,neq hcd hec hed⟩
  obtain ⟨u,h₁,q⟩ := rotate_quad hm hs hia hib hic hid
  obtain ⟨v,h₂,r⟩ := rotate_quad hm ht hoa hob hoc hod
  have hh := Nat.mul_pos (by decide : 0<2) (positive hm)
  have h₃ : u^(2*m)=1 := by rw [mul_comm,pow_mul,h₁,sign_square hs]
  have h₄ : v^(2*m)=1 := by rw [mul_comm,pow_mul,h₂,sign_square ht]
  have hn := unit_ne (root_unit hh h₃)
  have hn' := unit_ne (root_unit hh h₄)
  let G := F.scale u⁻¹ v⁻¹
  have hG : Relation (2*m) F G :=
    Relation.scale hh (by rw [inv_pow,h₃,inv_one]) (by rw [inv_pow,h₄,inv_one])
  have he {x y : ℂ} (h : F.Holds x y) : G.Holds (u*x) (v*y) := by
    rw [show G=_ from rfl,Form.scale_iff,inv_mul_cancel_left₀ hn,inv_mul_cancel_left₀ hn']
    exact h
  obtain ⟨p,hp,⟨R⟩⟩ := ready_of_quad hm (scale_proper hf (inv_ne_zero hn) (inv_ne_zero hn'))
    (scale_mixed hg (inv_ne_zero hn) (inv_ne_zero hn')) q r (hx.rotate hn) (hy.rotate hn')
    (he hea) (he heb) (he hec) (he hed)
  exact ⟨p,hp,⟨hG.trans R hh⟩⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
