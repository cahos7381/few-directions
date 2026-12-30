/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadPanel

/-!
# Recovering the trace parameters from four dyadic pairs
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {a d r s t w x y z u b c : ℂ} {k h n : ℕ}

theorem nonzero_minus (hn : 0<n) (hx : x^n= -1) : x≠0 := by
  intro e
  rw [e,zero_pow hn.ne'] at hx
  norm_num at hx

theorem decompose (hn : 0<n) (hy : y≠0) (hx : x^n= -1) (hz : (z/y)^n= -1) :
    ∃ a d r : ℂ, x=d*r ∧ y=a*r ∧ z=a*d ∧ r^(2*n)=1 ∧ d^n= -r^n := by
  have nu := nonzero_minus hn hx
  have nv := nonzero_minus hn hz
  have nw : z≠0 := by intro e;rw [e,zero_div] at nv;exact nv rfl
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (x*(z/y)) (show 0<2 by decide)
  have nd : d≠0 := by
    intro e;rw [e,zero_pow (by decide : (2:ℕ)≠0)] at hd;exact mul_ne_zero nu nv hd.symm
  have hp : d^(2*n)=1 := by rw [pow_mul,hd,mul_pow,hx,hz];norm_num
  have hr : d^n= -(x/d)^n := by
    rw [div_pow,hx,neg_div,neg_neg,eq_div_iff (pow_ne_zero _ nd),←sq,←pow_mul,mul_comm];exact hp
  refine ⟨z/d,d,x/d,by field_simp,?_,by field_simp,?_,hr⟩
  · field_simp at hd ⊢
    linear_combination hd
  rw [div_pow,hp,div_one,mul_comm,pow_mul,hx];norm_num

theorem turn_residual (hv : v 2<1) (hh : 0<h) (hb : b^h=1) (he : v (b-1)=1)
    (ht : t^(2^k)=1) (hk : b=w*t) :
    ∃ j : ℕ, 0<j ∧ w^j=1 ∧ v (w-1)=1 := by
  have hw : w^(h*2^k)=1 := by
    have hh' := congrArg (· ^ (2^k)) hb
    rw [hk,←pow_mul,mul_pow,mul_comm h,pow_mul t,ht,one_pow,mul_one,one_pow] at hh'
    rwa [mul_comm]
  have hu : v w=1 := valroot _ (by positivity) ((mem_roots (by positivity)).mpr hw)
  refine ⟨_,by positivity,hw,(v.map_sub_le hu.le (map_one v).le).antisymm ?_⟩
  by_contra! hl
  have hs : v (w*(t-1))<1 := by rw [map_mul,hu,one_mul];exact dyadic_close hv ht
  have hg := v.map_add_lt hs hl
  rw [show w*(t-1)+(w-1)=b-1 by rw [hk];ring,he] at hg
  exact lt_irrefl _ hg

def block (x y z u b c : ℂ) : Finset (ℂ × ℂ) :=
  {(1,1),(x,u),(y,b),(z,c)}

theorem raw (hv : v 2<1) (hh : 0<h) (hb : b^h=1) (he : v (b-1)=1)
    (hx : x^(2^k)= -1) (hy : y^(2*2^k)= -1) (hz : (z/y)^(2^k)= -1)
    (hu : u^(2*2^k)= -1) (ht : (c/b)^(2*2^k)= -1) (hc : Quad x y z u b c) :
    Pattern (block x y z u b c) := by
  have hnb : b≠0 := by intro e;rw [e,zero_pow hh.ne'] at hb;exact zero_ne_one hb
  obtain ⟨a,d,r,rfl,rfl,rfl,hr,hd⟩ :=
    decompose (by positivity) (nonzero_minus (by positivity) hy) hx hz
  obtain ⟨w,s,t,rfl,rfl,rfl,hf,hs⟩ := decompose (by positivity) hnb hu ht
  rw [mul_pow,hr,mul_one] at hy
  obtain ⟨j,hj,hw,he'⟩ := turn_residual hv hh hb he
    (show t^(2^(k+2))=1 by rw [pow_succ',pow_succ'];exact hf) rfl
  rcases sign_half hf with h|h
  · have g : Angles k a d r s t := ⟨hy,hs.trans (congrArg Neg.neg h),hr,h,hd⟩
    exact g.pattern hv hj hw he' hc
  have hd₁ : d^(2*2^k)=1 := by rw [mul_comm,pow_mul,hd,neg_sq,←pow_mul,mul_comm];exact hr
  have g : Angles k a r d t s := ⟨hy,h,hd₁,by rw [hs,h,neg_neg],by rw [hd,neg_neg]⟩
  have hp := g.pattern hv hj hw he' (by rw [mul_comm r d,mul_comm t s];exact hc.swap)
  have hq : block (d*r) (a*r) (a*d) (s*t) (w*t) (w*s)=panel a r d t s w := by
    ext q;simp [block,panel,mul_comm r d,mul_comm t s,or_comm]
  rw [hq];exact hp


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
