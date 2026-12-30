/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadOrder

/-!
# A four-row normal form for dyadic equality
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
  {a d r s t w x y z u b c : ℂ} {k h : ℕ} {F : Form}

def Quad (x y z u b c : ℂ) : Prop :=
  (1-x)*(y-z)*((1-b)*(u-c))=(1-u)*(b-c)*((1-y)*(x-z))

def panel (a d r s t w : ℂ) : Finset (ℂ × ℂ) :=
  {(1,1),(d*r,s*t),(a*r,w*t),(a*d,w*s)}

def Pattern (P : Finset (ℂ × ℂ)) : Prop :=
  ∃ (k : ℕ) (a d r s t w : ℂ), Angles k a d r s t ∧ IsPrimitiveRoot w 3 ∧
    Mark a d r s t ∧ P=panel a d r s t w

theorem quad_of_holds (hf : F.Proper) (ho : F.Holds 1 1)
    (hp : F.Holds x u) (hq : F.Holds y b) (hr : F.Holds z c) :
    Quad x y z u b c := by
  unfold Quad
  linear_combination Packing.cross hf ho hr hp hq

theorem Quad.swap (h : Quad x y z u b c) : Quad x z y u c b := by
  unfold Quad at h ⊢
  linear_combination -h

theorem paired_traces (ha : a≠0) (hd : d≠0) (hr : r≠0) :
    (1-d*r)*(a*r-a*d)=a*d*r*(tr d-tr r) ∧
    (1-a*r)*(d*r-a*d)=a*d*r*(tr a-tr r) := by
  unfold tr
  constructor <;> field_simp <;> ring

namespace Angles

variable (g : Angles k a d r s t)
include g

theorem minus : Angles k a d r (-s) (-t) := by
  exact ⟨g.input,by rw [(even_two_mul _).neg_pow,g.slope],g.high,
    by rw [(even_two_mul _).neg_pow,g.low],g.split⟩

theorem trace_rule (hw : w≠0) : Quad (d*r) (a*r) (a*d) (s*t) (w*t) (w*s) ↔
    (tr d-tr r)*(tr w-tr t)=(tr s-tr t)*(tr a-tr r) := by
  obtain ⟨h₀,h₁⟩ := paired_traces g.ax g.ds g.rx
  obtain ⟨h₂,h₃⟩ := paired_traces hw g.sy g.ty
  rw [Quad,h₀,h₁,h₂,h₃]
  have hp : a*d*r*(w*s*t)≠0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero g.ax g.ds) g.rx) (mul_ne_zero (mul_ne_zero hw g.sy) g.ty)
  constructor
  · intro he
    apply mul_left_cancel₀ hp
    linear_combination he
  intro he
  linear_combination (a*d*r*(w*s*t))*he

theorem mark_iff (hw : IsPrimitiveRoot w 3) : Quad (d*r) (a*r) (a*d) (s*t) (w*t) (w*s) ↔
    Mark a d r s t := by
  rw [g.trace_rule (hw.ne_zero (by decide)),tr_three hw]
  constructor
  · intro he;apply g.solve;linear_combination -he
  intro he;linear_combination -he.equation g.ax

theorem can_cancel : tr d≠tr r := by
  rw [Ne,tr_eq g.ds g.rx]
  have hp : r^(2^k)≠0 := pow_ne_zero _ g.rx
  have hh := g.split
  rintro (hd|hd)
  · exact hp (neg_eq_self.mp ((congrArg (· ^ (2^k)) hd.symm).trans hh).symm)
  rw [hd,inv_pow] at hh
  rcases sign_half g.high with h|h <;> rw [h] at hh <;> norm_num at hh

theorem determine (hw : w≠0)
    (hc : Quad (d*r) (a*r) (a*d) (s*t) (w*t) (w*s)) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : ℂ, x^(2^(k+2))=1 → σ x=x) : σ (tr w)=tr w := by
  have he := (g.trace_rule hw).mp hc
  have hf := congrArg σ he
  have hp {x : ℂ} (hx : Sign (x^(2*2^k))) : σ (tr x)=tr x := by
    rw [tr_map,hσ x (by rw [pow_succ',pow_succ'];exact rooted hx)]
  simp only [map_mul,map_sub,hp (Or.inr g.input),hp (Or.inl g.middle),
    hp (Or.inl g.high),hp (Or.inl g.low),hp (Or.inr g.slope)] at hf
  apply mul_left_cancel₀ (sub_ne_zero.mpr g.can_cancel)
  linear_combination hf - he

theorem pattern (hv : v 2<1) (hh : 0<h) (hw : w^h=1) (he : v (w-1)=1)
    (hc : Quad (d*r) (a*r) (a*d) (s*t) (w*t) (w*s)) : Pattern (panel a d r s t w) := by
  have hn : w≠0 := by intro hx;rw [hx,zero_pow hh.ne'] at hw;exact zero_ne_one hw
  rcases trace_cube hv hh hw he (g.determine hn hc) with hp|hp
  · exact ⟨k,a,d,r,s,t,w,g,hp,(g.mark_iff hp).mp hc,rfl⟩
  refine ⟨k,a,d,r,-s,-t,-w,g.minus,hp,(g.minus.mark_iff hp).mp ?_,?_⟩
  · simpa using hc
  simp [panel]

end Angles


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
