module

public import Addenda.Configurations.OrderSix

/-!
# The six new directions occur at every admissible base order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

def diff (z : ℂ) (i : ℕ) := z^i - conj (z^i)

def observe (z : ℂ) (i : ℕ) := diff z i / diff z 1

theorem obs_real (z : ℂ) (i : ℕ) : conj (observe z i) = observe z i := by
  rw [observe,diff,diff,map_div₀,map_sub,map_sub,conj_conj,conj_conj,
    ←neg_sub (z^i),←neg_sub (z^1),neg_div_neg_eq]

theorem obs_mem (hz : ‖z‖ = 1) (i : ℕ) : observe z i ∈ ℚ⟮z⟯ := by
  have ha := mem_adjoin_simple_self ℚ z
  have he : conj z = z⁻¹ := by
    apply mul_left_cancel₀ (unit_ne hz)
    rw [unit_conj hz,mul_inv_cancel₀ (unit_ne hz)]
  have hm (j : ℕ) : diff z j ∈ ℚ⟮z⟯ := by
    rw [diff,map_pow,he]
    exact sub_mem (pow_mem ha _) (pow_mem (inv_mem ha) _)
  exact div_mem (hm i) (hm 1)

theorem diff_norm (hz : ‖z‖ = 1) (i : ℕ) : ‖diff z i‖ = ‖-1+1*z^(2*i)‖ := by
  have hi : ‖z^i‖ = 1 := by rw [norm_pow,hz,one_pow]
  rw [←one_mul ‖diff z i‖,←hi,←norm_mul,diff,mul_sub,unit_conj hi,
    pow_mul',pow_two,one_mul,add_comm,sub_eq_add_neg]

theorem diff_dist (hz : IsPrimitiveRoot z h) (hh : 0 < h)
    {i j : ℕ} (hlt : i < j) (hij : 2*(i+j) < h) : ‖diff z i‖ ≠ ‖diff z j‖ := by
  have hu := pow_unit hh hz.pow_eq_one
  rw [diff_norm hu,diff_norm hu]
  intro he
  have h : ‖z^(2*i)‖ = 1 := by rw [norm_pow,hu,one_pow]
  have h' : ‖z^(2*j)‖ = 1 := by rw [norm_pow,hu,one_pow]
  have hl : (z^(2*i)) * conj (z^(2*i)) = (z^(2*j)) * conj (z^(2*j)) := by
    rw [unit_conj h,unit_conj h']
  have hc (a : ℂ) (ha : ‖a‖ = 1) :
      (↑(‖-1+1*a‖^2 : ℝ) : ℂ) = 2-(a+conj a) := by
    rw [←Complex.normSq_eq_norm_sq,←mul_conj,map_add,map_mul,map_neg,map_one]
    linear_combination unit_conj ha
  have hs := hc _ h
  rw [he,hc _ h'] at hs
  have hp : (z^(2*i)-z^(2*j))*(z^(2*i)-conj (z^(2*j))) = 0 := by
    linear_combination z^(2*i)*hs - hl
  rcases mul_eq_zero.mp hp with hp|hp
  · have := hz.pow_inj (by omega) (by omega) (sub_eq_zero.mp hp)
    omega
  have hpow : z^(2*(i+j)) = 1 := by
    rw [mul_add,pow_add,sub_eq_zero.mp hp,mul_comm,unit_conj h']
  exact hz.pow_ne_one_of_pos_of_lt (by omega) hij hpow


theorem diff_ne (hz : IsPrimitiveRoot z h) {i : ℕ}
    (hi : 0 < i) (hlt : 2*i < h) : diff z i ≠ 0 := by
  intro he
  have hn := diff_dist hz (by omega) hi (by omega)
  apply hn
  rw [he]
  simp [diff]

theorem obs_base (hb : 12 ≤ h) (hd : 6 ∣ h) (hz : IsPrimitiveRoot z h) :
    Base h (observe z 3) (observe z 2) := by
  have hh : 0 < h := by omega
  have hu := pow_unit hh hz.pow_eq_one
  have h₁ := diff_ne hz (i := 1) (by decide) (by omega)
  have h₂ := diff_ne hz (i := 2) (by decide) (by omega)
  have h₃ := diff_ne hz (i := 3) (by decide) (by omega)
  refine ⟨hh,hd,⟨z,hz.pow_eq_one,obs_mem hu 3,obs_mem hu 2⟩,obs_real _ _,obs_real _ _,
    div_ne_zero h₃ h₁,div_ne_zero h₂ h₁,?_,?_,?_⟩
  · rw [observe,norm_div,Ne,div_eq_one_iff_eq (norm_ne_zero_iff.mpr h₁)]
    exact Ne.symm (diff_dist hz hh (by decide) (by omega))
  · rw [observe,norm_div,Ne,div_eq_one_iff_eq (norm_ne_zero_iff.mpr h₁)]
    exact Ne.symm (diff_dist hz hh (by decide) (by omega))
  intro he
  have hn : ‖observe z 3‖ = ‖observe z 2‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · rw [he]
    rw [he,norm_neg]
  rw [observe,observe,norm_div,norm_div,div_left_inj₀ (norm_ne_zero_iff.mpr h₁)] at hn
  exact diff_dist hz hh (by decide : 2 < 3) (by omega) hn.symm

theorem obs_target (hz : IsPrimitiveRoot z h) (hb : 12 ≤ h) :
    target (observe z 3) (observe z 2) (-conj z) = z := by
  have h₁ := diff_ne hz (i := 1) (by decide) (by omega)
  have hu := unit_conj (pow_unit (by omega) hz.pow_eq_one)
  have he : observe z 3 + observe z 2 * -conj z = z^2 := by
    rw [observe,observe,div_mul_eq_mul_div,←add_div,div_eq_iff h₁]
    simp only [diff,map_pow,pow_one]
    ring
  rw [target,he,neg_neg]
  linear_combination z * hu

theorem six_example (hb : 12 ≤ h) (hd : 6 ∣ h) (hz : IsPrimitiveRoot z h) :
    (wheel 1 (observe z 3) ∩ wheel 1 (observe z 2)).ncard =
      (common h (observe z 3) (observe z 2)).card + 6 := by
  have h₂ : 2 ∣ h := dvd_trans (by decide : 2 ∣ 6) hd
  have h₃ : 3 ∣ h := dvd_trans (by decide : 3 ∣ 6) hd
  rw [(obs_base hb hd hz).gate]
  refine ⟨-conj z,?_,?_⟩
  · rw [Even.neg_pow (even_iff_two_dvd.mpr h₂),conjugate hz.pow_eq_one]
  rw [obs_target hz hb]
  refine ⟨hz.pow_eq_one,?_⟩
  have := Nat.mul_div_cancel' h₃
  exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)

end Conductor

end Directions
