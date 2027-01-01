/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDBudget
public import Facets31.Taper.CGTaperDUniform

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! The dual upper bound with optional anchors. The final extra d+1
terms cover all directions internal to the template. -/

open Real

variable {d k : ℕ} {q : ℂ} {W : Finset ℂ}

theorem inverse_infinite (hi : Infinite q) : Infinite q⁻¹ := by
  intro n hn h
  rw [inv_pow,inv_eq_one] at h
  exact hi n hn h

theorem joint_upper (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hq : q≠0) (hi : Infinite q) (v : Fin d → ℂ) :
    ∃ A : Finset ℂ, A.card=k ∧
      (joint A q v:ℝ)*log k≤(k:ℝ)*(main d (log (log k))+20*d/log (log k)) := by
  let e := ⌊budget d k⌋₊
  let K := k+e
  have hx : 1<(k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have hp := zero_lt_one.trans hx
  have hL := log_pos hx
  have h : (k:ℝ)≤K := by exact_mod_cast Nat.le_add_right k e
  have hK : (K:ℝ)=(k:ℝ)+e := by unfold K;push_cast;rfl
  obtain ⟨hb,hb'⟩ := budget_bounds hd hx hl ha
  have he : (e:ℝ)≤budget d k := Nat.floor_le hb
  have h' : (K:ℝ)≤(k:ℝ)+k/(log (log k))^2 := by rw [hK];gcongr;exact he.trans hb'
  have hu := log_le_log hp h
  have hv := log_le_log hL hu
  obtain ⟨B,_,hc,ht⟩ := simplex_upper_uniform (W:=∅) (k:=K) hd
    (hk.trans (Nat.le_add_right k e)) (by simp) (by linarith only [hl,hv])
    (ha.trans hu) (inv_ne_zero hq) (inverse_infinite hi) v
  simp only [card_empty,Nat.cast_zero,zero_add] at ht
  have h₁ := ht.trans ((compare_values hd hx hl ha h h').trans (floor_lower hd hx hl))
  have h₂ : (missed B q⁻¹ v).card ≤ e := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (hL.trans_le hu)
    exact h₁.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg e))
  obtain ⟨A,hA,hm⟩ := (duality hq v k e).mpr ⟨B,hc,h₂⟩
  exact ⟨A,hA,(le_div_iff₀ hL).mp ((Nat.cast_le.mpr hm).trans he)⟩

theorem joint_marked (hd : 1≤d) (hk : 2≤k) (hw : W.card≤2)
    (hl : 64≤log (log k)) (ha : (d:ℝ)^2≤log k)
    (hq : q≠0) (hi : Infinite q) (v : Fin d → ℂ) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((joint A q v+(d+1):ℕ):ℝ)*log k≤(k:ℝ)*(main d (log (log k))+28*d/log (log k)) := by
  obtain ⟨A,hA,hm⟩ := joint_upper hd hk hl ha hq hi v
  obtain ⟨B,hB,hc,h⟩ := adjust (A:=A) (by rw [hA];exact hw.trans hk : W.card≤A.card) q v
  have hu : joint B q v+(d+1)≤joint A q v+8*d := by
    have ht := Nat.mul_le_mul_left (d+2) hw
    omega
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (log_natCast_nonneg k)
  rw [Nat.cast_add (joint A q v) (8*d),Nat.cast_mul,Nat.cast_ofNat] at hv
  have hh := mul_le_mul_of_nonneg_left (rounding_room (d:=1) (by decide)
    (by exact_mod_cast (show 1<k from hk) : 1<(k:ℝ)) hl) (Nat.cast_nonneg d)
  rw [Nat.cast_one] at hh
  refine ⟨B,hB,hc.trans hA,?_⟩
  simp only [div_eq_mul_inv] at hm hh ⊢
  linarith only [hv,hh,hm]

end Directions.Critical.ComplexGap.SharpD
