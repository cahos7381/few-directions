/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfStrict

/-!
# Trace coordinates on four-point dyadic samples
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

variable {a d r s t w u b : ℂ} {k n : ℕ}

def tr (u : ℂ) := u + u⁻¹

theorem tr_neg (u : ℂ) : tr (-u)= -tr u := by simp [tr,add_comm]

theorem tr_inv (u : ℂ) : tr u⁻¹=tr u := by simp [tr,add_comm]

theorem tr_map (σ : ℂ ≃+* ℂ) (u : ℂ) : σ (tr u)=tr (σ u) := by simp [tr]

theorem tr_eq (hu : u≠0) (hb : b≠0) : tr u=tr b ↔ u=b ∨ u=b⁻¹ := by
  rw [←sub_eq_zero,←sub_eq_zero (a:=u) (b:=b),←sub_eq_zero (a:=u) (b:=b⁻¹),←mul_eq_zero]
  rw [show (u-b)*(u-b⁻¹)=u*(tr u-tr b) by unfold tr;field_simp;ring]
  exact (mul_eq_zero.trans (or_iff_right hu)).symm

theorem tr_square (hu : u≠0) : tr u^2=tr (u^2)+2 := by
  unfold tr;field_simp;ring

theorem tr_zero (hu : u≠0) : tr u=0 ↔ u^2= -1 := by
  rw [←mul_eq_zero_iff_left hu,tr,show u*(u+u⁻¹)=u^2+1 by field_simp]
  exact add_eq_zero_iff_eq_neg

theorem tr_product (hu : u≠0) (hb : b≠0) : tr u*tr b=tr (u*b)+tr (u/b) := by
  unfold tr;field_simp;ring

theorem tr_two (hu : u≠0) : tr u=2 ↔ u=1 := by
  rw [show (2:ℂ)=tr 1 by norm_num [tr],tr_eq hu one_ne_zero,inv_one,or_self]

theorem tr_three (hw : IsPrimitiveRoot w 3) : tr w= -1 := by
  have hn := hw.ne_zero (by decide)
  apply mul_left_cancel₀ hn
  rw [tr,mul_add,mul_inv_cancel₀ hn]
  linear_combination primitive_cube hw

structure Angles (k : ℕ) (a d r s t : ℂ) : Prop where
  input : a^(2*2^k)= -1
  slope : s^(2*2^k)= -1
  high : r^(2*2^k)=1
  low : t^(2*2^k)=1
  split : d^(2^k)= -r^(2^k)

namespace Angles
variable (h : Angles k a d r s t)
include h

theorem middle : d^(2*2^k)=1 := by
  rw [mul_comm, pow_mul,h.split,neg_sq,←pow_mul,mul_comm]; exact h.high

theorem ax : a≠0 := by
  intro e
  have := h.input
  rw [e,zero_pow (by positivity)] at this
  norm_num at this

theorem ds : d≠0 := by
  intro e
  have := h.middle
  rw [e,zero_pow (by positivity)] at this
  exact zero_ne_one this

theorem rx : r≠0 := by
  intro e
  have := h.high
  rw [e,zero_pow (by positivity)] at this
  exact zero_ne_one this

theorem sy : s≠0 := by
  intro e
  have := h.slope
  rw [e,zero_pow (by positivity)] at this
  norm_num at this

theorem ty : t≠0 := by
  intro e
  have := h.low
  rw [e,zero_pow (by positivity)] at this
  exact zero_ne_one this

end Angles

def Mark (a d r s t : ℂ) : Prop :=
  (∃ ε : ℂ, Sign ε ∧ tr s=ε*tr a ∧
    ((tr r=2*ε ∧ tr t= -2 ∧ tr d=ε*tr (a^2)) ∨
    (tr d= -2*ε ∧ tr r= -ε*tr (a^2) ∧ tr t=tr (a^2)))) ∨
  (tr t=0 ∧ tr r=0 ∧ tr d= -(tr a*tr s))

theorem Mark.equation (h : Mark a d r s t) (ha : a≠0) :
    (tr d-tr r)*(1+tr t)=(tr t-tr s)*(tr a-tr r) := by
  have ht := tr_square ha
  rcases h with ⟨ε,hε,hs,⟨hr,hb,hd⟩|⟨hd,hr,hb⟩⟩|⟨hs,hr,hd⟩
  · rw [hr,hb,hd,hs,eq_sub_iff_add_eq.mpr ht.symm]
    rcases hε with rfl|rfl <;> ring
  · rw [hr,hb,hd,hs,eq_sub_iff_add_eq.mpr ht.symm]
    rcases hε with rfl|rfl <;> ring
  rw [hr,hs,hd];ring


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
