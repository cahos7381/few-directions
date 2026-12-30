/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadRoot

/-!
# Strict expansion on each of the three dyadic patterns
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
  {k : ℕ} {a d r s t w : ℂ} {q : Γ} {I J K L : ℂ × ℂ}

def SameRatio (v : Valuation ℂ Γ) (q : Γ) (I J : ℂ × ℂ) : Prop :=
  v (I.1-J.1)=q*v (I.2-J.2)

theorem SameRatio.symm (h : SameRatio v q I J) : SameRatio v q J I := by
  unfold SameRatio
  rw [v.map_sub_swap (J.1),v.map_sub_swap (J.2)]
  exact h

theorem SameRatio.refl (I : ℂ × ℂ) : SameRatio v q I I := by simp [SameRatio]

theorem of_six (hq : 0<q) (ht : q<1)
    (h₁ : SameRatio v q I J) (h₂ : SameRatio v q I K) (h₃ : SameRatio v q I L)
    (h₄ : SameRatio v q J K) (h₅ : SameRatio v q J L) (h₆ : SameRatio v q K L) :
    Expands v {I,J,K,L} Prod.fst Prod.snd := by
  intro i hi
  refine ⟨q,hq,ht,?_⟩
  intro j hj
  change SameRatio v q i j
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | exact SameRatio.refl _ | assumption | apply SameRatio.symm;assumption

namespace Angles
variable (g : Angles k a d r s t)
include g

theorem signs :
    a^(2^(k+1))= -1 ∧ d^(2^(k+1))=1 ∧ r^(2^(k+1))=1 ∧
    s^(2^(k+1))= -1 ∧ t^(2^(k+1))=1 := by
  rw [pow_succ'];exact ⟨g.input,g.middle,g.high,g.slope,g.low⟩

theorem expands (hv : v 2<1) (hw : IsPrimitiveRoot w 3) :
    Expands v (panel a d r s t w) Prod.fst Prod.snd := by
  obtain ⟨ha,hd,hr,hs,ht⟩ := g.signs
  let q := v (a-1)
  have hq : q^(2^(k+1))=v 2 := level hv ha
  have hq' : (q^2)^(2^k)=v 2 := by rw [←pow_mul,←pow_succ',hq]
  have hp : 0<q := by
    apply pos_iff_ne_zero.mpr
    intro e;rw [e,zero_pow (by positivity)] at hq
    exact (show v 2≠0 by simp) hq.symm
  have hu : q<1 := pure_close hv (Or.inr ha)
  have h₁ : (d*r)^(2^(k+1))=1 := by rw [mul_pow,hd,hr,mul_one]
  have h₂ : (a*r)^(2^(k+1))= -1 := by rw [mul_pow,ha,hr,mul_one]
  have h₃ : (a*d)^(2^(k+1))= -1 := by rw [mul_pow,ha,hd,mul_one]
  have h₄ : (s*t)^(2^(k+1))= -1 := by rw [mul_pow,hs,ht,mul_one]
  have h₅ : (1:ℂ)^(2^(k+1))=1 := one_pow _
  have hx {x y : ℂ} (h₀ : x^(2^(k+1))=1) (h : y^(2^(k+1))= -1) :
      v (x-y)=q := distance hv hq (pure (Or.inr h)) (by rw [h₀,h,neg_neg])
  have hy {x y : ℂ} (h₀ : Sign (x^(2^(k+1)))) (h : Sign (y^(2^(k+1)))) :
      v (x-w*y)=1 := separate hv hw h₀ h
  apply of_six hp hu
  · change v (1-d*r)=q*v (1-s*t)
    rw [hx h₅ h₄,←sq]
    exact distance hv hq' (pure (Or.inl h₁)) (by
      rw [one_pow,mul_pow,g.split,neg_mul,←sq,←pow_mul,mul_comm (2^k),g.high,neg_neg])
  · change v (1-a*r)=q*v (1-w*t)
    rw [hx h₅ h₂,hy (Or.inl h₅) (Or.inl ht),mul_one]
  · change v (1-a*d)=q*v (1-w*s)
    rw [hx h₅ h₃,hy (Or.inl h₅) (Or.inr hs),mul_one]
  · change v (d*r-a*r)=q*v (s*t-w*t)
    rw [hx h₁ h₂,hy (Or.inr h₄) (Or.inl ht),mul_one]
  · change v (d*r-a*d)=q*v (s*t-w*s)
    rw [hx h₁ h₃,hy (Or.inr h₄) (Or.inr hs),mul_one]
  change v (a*r-a*d)=q*v (w*t-w*s)
  rw [←mul_sub w,map_mul,valroot v (by decide) ((mem_roots (by decide : 0<3)).mpr hw.pow_eq_one),
    one_mul,hx ht hs,←sq]
  exact distance hv hq' (pure (Or.inr h₃)) (by rw [mul_pow,mul_pow,g.split,mul_neg,neg_neg])

end Angles


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
