module

public import Lift30.Background.Rigidity.CloseEqualClimb

/-!
# Excluding a double step and pinning both endpoints by antipodality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem Pair.no_double (f : Pair S r d δ) (hw : w^(2*r*d)=1)
    (he : shadow S d=shift c (arc ((w^2)^d)⁻¹ (r+1))) : False := by
  have ha : ((w^2)^d)⁻¹ ^ r = 1 := by
    rw [inv_pow,←pow_mul w 2 d,←pow_mul,mul_right_comm 2 d r,hw,inv_one]
  have hs : arc ((w^2)^d)⁻¹ (r+1)⊆roots r := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := mem_arc.mp hx
    exact power_root f.width ha _
  have ht := f.shadow_size
  rw [he] at ht
  have hu : (shift c (arc ((w^2)^d)⁻¹ (r+1))).card≤r :=
    card_image_le.trans ((card_le_card hs).trans (card_roots f.width).le)
  omega

theorem Pair.oriented (f : Pair S r d δ) (h : Hop g (2*r*d))
    (he : shadow S d=shift c (arc (g^d)⁻¹ (r+1))) :
    g=Margin.base (2*r*d) ∨ g=(Margin.base (2*r*d))⁻¹ := by
  obtain ⟨w,hz,hw⟩ := h
  rcases hw with rfl|rfl
  · exact hz
  have hp : IsPrimitiveRoot w (2*r*d) := by
    rcases hz with rfl|rfl
    · exact base_prim f.hp
    exact (base_prim f.hp).inv
  exact (f.no_double hp.pow_eq_one he).elim

theorem opposite_ends (hr : 0<r) (hw : IsPrimitiveRoot w (2*r))
    (h₁ : 1∈shift c (arc w (r+1))) (h₂ : -1∈shift c (arc w (r+1))) :
    c=1 ∨ c= -1 := by
  obtain ⟨x,hx,hx'⟩ := mem_shift.mp h₁
  obtain ⟨y,hy,hy'⟩ := mem_shift.mp h₂
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
  by_cases ha : i=r
  · rw [ha,half_neg hw hr,mul_neg_one] at hx'
    exact .inr (neg_eq_iff_eq_neg.mp hx')
  by_cases hb : j=r
  · rw [hb,half_neg hw hr,mul_neg_one] at hy'
    exact .inl (neg_inj.mp hy')
  have hz : c≠0 := by intro e;simp [e] at hx'
  exact (power_separate hw (by omega : i<r) (by omega : j<r)
    (mul_left_cancel₀ hz (by rw [hx',mul_neg,hy',neg_neg]))).elim

theorem Pair.orient_arc (f : Pair S r d δ) (hw : IsPrimitiveRoot w (2*r))
    (he : shadow S d=shift c (arc w (r+1))) : c=1 ∨ c= -1 := by
  apply opposite_ends f.width hw
  · rw [←he];exact f.signs (by norm_num)
  rw [←he];exact f.signs (by norm_num)

end Turn.Rim

end Directions
