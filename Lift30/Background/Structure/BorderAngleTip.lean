module

public import Lift30.Background.Structure.BorderAngleBands

/-!
# The asymmetric end of the one-puncture label interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem low_even (hg : ‖g‖=1) (ha : 0<angle g) (hb : angle g<pi)
    (hk : 2≤k) (he : k%2=0) :
    Low g k ↔ ((k+1:ℕ):ℝ)*(pi-angle g)<pi := by
  constructor
  · intro h
    let α := pi-angle g
    have hp : 0<α := sub_pos.mpr hb
    have hα : α<pi := sub_lt_self _ ha
    have h₁ : g.re= -Real.cos α := by
      rw [show α=pi-angle g from rfl,Real.cos_pi_sub,neg_neg,cos_angle hg]
    have h₄ : (k:ℝ)*α+α<pi := by
      apply alternating_bound hp le_rfl hα
      intro i hi hh
      have hv := h i hi (by omega)
      rw [h₁,even_value hg (by omega)] at hv
      change -Real.cos α<Real.cos (i*α) at hv
      linarith
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact h₄
  intro h i hi hn
  exact (low_one_iff hg ha hb (by omega) (by omega)).mpr h i (by omega) hn

theorem odd_list (hw : ‖w‖=1) (hq : 3≤q) (hd : Distinct w (4*q+1)) :
    x∈products (punctured w q) ↔ ∃ i, 2≤ i ∧ i≤4*q+1 ∧ w^i=x := by
  rw [missing_labels hw (by omega) hd,mem_tile]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨2+i,by omega,by omega,pow_add ..⟩
  rintro ⟨i,hi,hl,rfl⟩
  exact ⟨i-2,by omega,by rw [←pow_add,Nat.add_sub_of_le hi]⟩

theorem odd_floor (hw : ‖w‖=1) (hq : 3≤q) (hd : Distinct w (4*q+1)) :
    OddPair w q ↔ Low w (2*q) := by
  let c := w^(2*q+2)
  have hz := unit_ne hw
  have hc : c∈products (punctured w q) :=
    (odd_list hw hq hd).mpr ⟨2*q+2,by omega,by omega,rfl⟩
  have h₀ : c≠0 := pow_ne_zero _ hz
  have h₁ : c*w=w^(2*q+3) := by rw [show 2*q+3=2*q+2+1 by omega,pow_succ]
  have h₂ : c*conj w=w^(2*q+1) := by
    simpa only [pow_one,show 2*q+2-1=2*q+1 by omega] using
      (backward_pow hw (i:=1) (k:=2*q+2) (by omega)).symm
  have ht : w≠conj w := by
    simpa only [pow_one] using hd.conj_ne hw (i:=1) (j:=1) (by omega) (by omega)
  rw [OddPair,←h₁,←h₂,symmetric_near (prod_unit (punctured_unit hw)) hc hw ht]
  constructor
  · intro h i hi he
    have hx : c*conj (w^i)∈products (punctured w q) :=
      (odd_list hw hq hd).mpr ⟨2*q+2-i,by omega,by omega,backward_pow hw (by omega)⟩
    have hv : c*conj (w^i)≠c*w := by
      intro e
      apply hd.conj_ne hw (i:=1) (j:=i) (by omega) (by omega)
      rw [pow_one];exact (mul_left_cancel₀ h₀ e).symm
    have hy : c*conj (w^i)≠c*conj w := by
      intro e
      apply he
      apply hd.inj hz (by omega) (by omega)
      rw [pow_one];exact (starRingEnd ℂ).injective (mul_left_cancel₀ h₀ e)
    simpa only [mul_div_cancel_left₀ _ h₀,conj_re] using h _ hx hv hy
  intro h z hZ h₃ h₄
  obtain ⟨r,hr,hl,rfl⟩ := (odd_list hw hq hd).mp hZ
  obtain ⟨i,hi,hz'⟩ := strip_cover (r:=r) (k:=2*q+2) (l:=2*q) hw (by omega) (by omega)
  have he : i≠1 := by
    rintro rfl
    rw [pow_one] at hz'
    exact h₄ (hz'.resolve_left h₃)
  change w^r=c*w^i ∨ w^r=c*conj (w^i) at hz'
  rcases hz' with h'|h' <;> rw [h',mul_div_cancel_left₀ _ h₀] <;>
    simpa only [conj_re] using h i hi he

theorem odd_window (hw : ‖w‖=1) (hq : 3≤q) (hd : Distinct w (4*q+1)) :
    OddPair w q ↔ ((2*q+1:ℕ):ℝ)*(pi-angle w)<pi := by
  obtain ⟨ha,hb⟩ := hd.range hw (by omega)
  exact (odd_floor hw hq hd).trans (low_even hw ha hb (by omega) (by omega))

end Turn.Margin

end Directions
