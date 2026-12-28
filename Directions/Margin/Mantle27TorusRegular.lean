module

public import Directions.Margin.Mantle27TorusSeparate

/-!
# Dyadic units and signs for the anchored polynomial
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {m : ℕ} {x s : ℂ}

/-- The sign convention is chosen to make the square congruence positive. -/
def P (x : ℂ) := x-2+x⁻¹

theorem P_integral (hm : Odd m) (hx : Sign (x^m)) : P x ∈ O := by
  obtain ⟨h₁,h₂,_⟩ := signed_mem hm.pos rfl hx
  have ht : (2:ℂ) ∈ O := by simp
  exact O.add_mem (O.sub_mem h₁ ht) h₂

theorem P_times (hx : x ≠ 0) : x * P x = (x-1)^2 := by
  unfold P
  field_simp
  ring

theorem P_good (hm : Odd m) (hx : Sign (x^m)) (hn : x^2 ≠ 1) :
    (P x)⁻¹ ∈ O := by
  obtain ⟨h₁,_,hne⟩ := signed_mem hm.pos rfl hx
  have h₂ := root_minus_inv hm (show (x^2)^m = 1 by
    rw [pow_right_comm,Frame.sq_sign hx]) hn
  have hz : (P x)⁻¹ = x*((x+1)*(x^2-1)⁻¹)^2 := by
    have h₃ : (x+1)*(x^2-1)⁻¹ = (x-1)⁻¹ := by
      have h' : x ≠ 1 := by intro he; apply hn; rw [he,one_pow]
      field_simp
      ring
    rw [h₃,inv_pow,← P_times hne,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hne,mul_one]
  rw [hz]
  exact O.mul_mem h₁ (O.pow_mem (O.mul_mem (O.add_mem h₁ O.one_mem) h₂) _)

theorem P_exclude (hP : P x ≠ 0)
    (hu : (P x)⁻¹ ∈ O) : x^2 ≠ 1 := by
  intro h
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · exact hP (by norm_num [P])
  apply half_not_mem
  have he : (2:ℂ)⁻¹ = -(P (-1))⁻¹-(P (-1))⁻¹ := by norm_num [P]
  rw [he]
  exact O.sub_mem (O.neg_mem hu) hu

theorem P_next (hm : Odd m) (hx : Sign (x^m)) (hP : P x ≠ 0)
    (hu : (P x)⁻¹ ∈ O) : (P (x^(m+2)))⁻¹ ∈ O := by
  have hh : Sign ((x^(m+2))^m) := by
    rw [pow_right_comm x (m+2) m,pow_add,Frame.sq_sign hx,mul_one]
    rcases hx with h|h
    · rw [h,one_pow]
      exact .inl rfl
    rw [h,hm.neg_one_pow]
    exact .inr rfl
  apply P_good hm hh
  rw [pow_add,mul_pow,Frame.sq_sign hx,one_mul]
  intro he
  rcases sq_eq_one_iff.mp he with h|h
  · exact P_exclude hP hu h
  have := Frame.sq_sign hx
  rw [pow_right_comm,h,hm.neg_one_pow] at this
  norm_num at this

theorem P_congr (hm : Odd m) (hx : Sign (x^m)) :
    ((P x)^2-x^m*P (x^(m+2)))/4 ∈ O := by
  have h₁ := P_integral hm hx
  have hn := (signed_mem hm.pos rfl hx).2.2
  rw [pow_add]
  rcases hx with h|h
  · rw [h,one_mul (x^2)]
    have he : ((P x)^2-1*P (x^2))/4 = -(P x) := by
      unfold P
      field_simp
      ring
    rw [he]
    exact O.neg_mem h₁
  rw [h,neg_one_mul (x^2)]
  have he : ((P x)^2-(-1)*P (-(x^2)))/4 = -(P x)-1 := by
    unfold P
    field_simp
    ring
  rw [he]
  exact O.sub_mem (O.neg_mem h₁) O.one_mem

end Dyadic

end Directions.Biquad
