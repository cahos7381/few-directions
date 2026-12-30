/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenAngle

/-!
# The two conjugate radii for each choice of the cubic phase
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

variable {m : ℕ} {z k p : ℂ}

def apex (z : ℂ) := 1+z-z^4
def mirrorApex (z : ℂ) := -z^7+z^4+z^3+z^2-z
def goldenPhase (z : ℂ) := -(z^5)

theorem half_thirty (hz : IsPrimitiveRoot z 30) : z^15= -1 := by
  apply Or.resolve_left (sq_eq_one_iff.mp ?_) (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  rw [←pow_mul];exact hz.pow_eq_one

theorem cyclo_thirty (hz : IsPrimitiveRoot z 30) :
    z^8+z^7-z^5-z^4-z^3+z+1=0 := by
  have h₁ : z^2-z+1≠0 := by
    intro h
    apply hz.pow_ne_one_of_pos_of_lt (by decide : (6:ℕ)≠0) (by decide)
    linear_combination (z^3-1)*(z+1)*h
  have h₂ : z^5+1≠0 := by
    intro h
    apply hz.pow_ne_one_of_pos_of_lt (by decide : (10:ℕ)≠0) (by decide)
    linear_combination (z^5-1)*h
  apply mul_left_cancel₀ (mul_ne_zero h₁ h₂)
  linear_combination half_thirty hz

theorem apex_conj (hz : IsPrimitiveRoot z 30) : conj (apex z)=mirrorApex z := by
  have hH := half_thirty hz
  have hP := cyclo_thirty hz
  have hl : conj z=z^29 := by simpa using conj_power (i:=1) (j:=29) hz (by decide) (by decide)
  have hr : conj (z^4)=z^26 := conj_power hz (by decide) (by decide)
  rw [apex,map_sub,map_add,map_one,hl,hr,mirrorApex]
  linear_combination (z^14-z^11)*hH+(-z^6+z^5-z^4+z^3-z^2+1)*hP

theorem phase_thirty (hz : IsPrimitiveRoot z 30) : goldenPhase z=z^20 := by
  have hH := half_thirty hz
  unfold goldenPhase
  linear_combination (-z^5)*hH

theorem apex_seventh (hz : IsPrimitiveRoot z 30) :
    apex (z^7)=z^5*conj (apex z) := by
  have hH := half_thirty hz
  have hP := cyclo_thirty hz
  rw [apex_conj hz,apex,mirrorApex]
  linear_combination (z^4-z^3+z^2-z)*hP+(-z^13)*hH+(z^5-z^4+z^3+1)*hP

theorem apex_sum (hz : IsPrimitiveRoot z 30) :
    (apex z)^4+(apex (z^7))^4=7*(goldenPhase z+1) := by
  have hH := half_thirty hz
  have hP := cyclo_thirty hz
  have h : apex (z^7)=z^5+z^4-z := by
    unfold apex;linear_combination (-z^13)*hH+(z^5-z^4+z^3+1)*hP
  rw [h,apex,goldenPhase]
  linear_combination (z^5+4*z^4+6*z^3+4*z^2-2*z-12)*hH+(-12*z^6+4*z^5-2*z^4+2*z^3+2*z^2+6)*hP

theorem apex_radius (hz : IsPrimitiveRoot z 30) : Radius 15 (apex z) (goldenPhase z) := by
  have hP := cyclo_thirty hz
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · have hu : -z∈cyc 15 := mem_cyc (by decide) (by rw [(by decide : Odd 15).neg_pow,half_thirty hz,neg_neg])
    have hv : z∈cyc 15 := by simpa using neg_mem hu
    exact sub_mem (add_mem (cyc 15).one_mem hv) (pow_mem hv _)
  · rw [phase_thirty hz,←pow_mul,show 20*15=30*10 by decide,pow_mul,hz.pow_eq_one,one_pow]
  · unfold goldenPhase
    linear_combination (z^2-z+1)*hP
  · rw [apex_conj hz,apex,mirrorApex]
    linear_combination (z^3-z^2+z-2)*hP
  have h := apex_sum hz
  rw [apex_seventh hz,mul_pow,←pow_mul,show 5*4=20 by decide,←phase_thirty hz] at h
  exact h

theorem phase_choice (hk : k^2+k+1=0) :
    ∃ z : ℂ,IsPrimitiveRoot z 30 ∧ k=goldenPhase z := by
  let z := Apex.edge 30
  have hz : IsPrimitiveRoot z 30 := Apex.edge_root (by decide)
  have h₁ := (apex_radius hz).cube
  have h₂ : (k-goldenPhase z)*(k+goldenPhase z+1)=0 := by linear_combination hk-h₁
  rcases mul_eq_zero.mp h₂ with h|h
  · exact ⟨z,hz,sub_eq_zero.mp h⟩
  refine ⟨z⁻¹,hz.inv,?_⟩
  have hn := pow_ne_zero 5 (hz.ne_zero (by decide))
  unfold goldenPhase at h h₁ ⊢
  rw [inv_pow]
  apply mul_left_cancel₀ hn
  rw [mul_neg,mul_inv_cancel₀ hn]
  linear_combination z^5*h+h₁

theorem Radius.fourth {k : ℂ} (d : Radius m p k) :
    ∃ z : ℂ,IsPrimitiveRoot z 30 ∧ p^4=(apex z)^4 := by
  obtain ⟨z,hz,hk⟩ := phase_choice d.cube
  have hs := apex_sum hz
  rw [←hk] at hs
  have ht := (apex_radius hz).equation
  rw [←hk] at ht
  have he : (p^4-(apex z)^4)*(p^4-(apex (z^7))^4)=0 := by
    linear_combination d.equation-ht+((apex z)^4-p^4)*hs
  rcases mul_eq_zero.mp he with h|h
  · exact ⟨z,hz,sub_eq_zero.mp h⟩
  exact ⟨z^7,hz.pow_of_coprime 7 (by decide),sub_eq_zero.mp h⟩

theorem odd_compose {n : ℕ} (hm : 0<m) (hn : 0<n) (hd : m∣n) : cyc m≤cyc n :=
  IntermediateField.adjoin_simple_le_iff.mpr (mem_cyc hn (power_lift hd (Apex.edge_root hm).pow_eq_one))

theorem Radius.model (d : Radius m p k) : ∃ z : ℂ,IsPrimitiveRoot z 30 ∧ (p=apex z ∨ p= -apex z) := by
  obtain ⟨z,hz,he⟩ := d.fourth
  have q := apex_radius hz
  have hm := Nat.mul_pos d.pos q.pos
  have ho := d.odd.mul q.odd
  have hmem : p / apex z∈cyc (m*15) :=
    div_mem (odd_compose d.pos hm (dvd_mul_right _ _) d.field)
      (odd_compose q.pos hm (dvd_mul_left _ _) q.field)
  have h₄ : (p/apex z)^4=1 := by rw [div_pow,he,div_self (pow_ne_zero _ q.nonzero)]
  have h₂ := torsion_order hm hmem (by decide) h₄
  rw [pow_mul] at h₂
  rw [show 4=2*2 by decide,pow_mul] at h₄
  have h := (sq_eq_one_iff.mp h₄).resolve_right (never_neg h₂ (one_pow _) ho)
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ q.nonzero)] at h
  exact ⟨z,hz,sq_eq_sq_iff_eq_or_eq_neg.mp h⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
