module

public import Directions.Margin.Mantle27TorusCard

/-!
# Rational roots have degree one and do not parameterize monomials
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Fibre

variable {F : Fibre} {S : Finset (ℂ × ℂ)}
  {x y : ℂ} {N D : ℂ[X]}

theorem coprime_constant (N : ℂ[X]) {c : ℂ} (hc : c ≠ 0) : IsCoprime N (C c) := by
  refine ⟨0,C c⁻¹,?_⟩
  rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ hc,map_one]

theorem cancel_root {g : ℂ[X]} (hg : g ≠ 0) (he : F.poly (g*N) (g*D) = 0) :
    F.poly N D = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hg)
  unfold poly at he ⊢
  linear_combination he

theorem split_degrees (hc : IsCoprime N D) (hd : D ≠ 0) (he : F.poly N D = 0) :
    N ≠ 0 ∧ N.natDegree ≤ 1 ∧ D.natDegree ≤ 1 ∧ F.P ∣ N*D := by
  have hn : N ≠ 0 := by
    intro h
    simp [poly,h,F.hf,F.hp,hd] at he
  have h₁ : N ∣ F.P := by
    apply (coprime_constant N F.hf).dvd_of_dvd_mul_left
    apply (hc.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨F.J*D-C F.d*F.P*N,?_⟩
    unfold poly at he
    linear_combination he
  have h₂ : D ∣ F.P := by
    apply (coprime_constant D F.hd).dvd_of_dvd_mul_left
    apply (hc.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨F.J*N-C F.f*F.P*D,?_⟩
    unfold poly at he
    linear_combination he
  have h₃ : F.P ∣ N*D := by
    apply F.cop.dvd_of_dvd_mul_left
    refine ⟨C F.d*N^2+C F.f*D^2,?_⟩
    unfold poly at he
    linear_combination -he
  have h₄ := natDegree_le_of_dvd (hc.mul_dvd h₁ h₂) F.hp
  rw [natDegree_mul hn hd] at h₄
  have h₅ : C F.d*F.P*N^2 = F.J*N*D - C F.f*F.P*D^2 := by
    unfold poly at he
    linear_combination he
  have h₆ : C F.f*F.P*D^2 = F.J*N*D - C F.d*F.P*N^2 := by
    unfold poly at he
    linear_combination he
  have h₇ := natDegree_sub_le (F.J*N*D) (C F.f*F.P*D^2)
  have h₈ := natDegree_sub_le (F.J*N*D) (C F.d*F.P*N^2)
  rw [← h₅] at h₇
  rw [← h₆] at h₈
  rw [mul_assoc (C F.d),mul_assoc (C F.f),natDegree_C_mul F.hd,natDegree_C_mul F.hf,
    natDegree_mul F.hp (pow_ne_zero 2 hn),natDegree_mul F.hp (pow_ne_zero 2 hd),
    natDegree_pow,natDegree_pow,natDegree_mul (mul_ne_zero F.hj hn) hd,
    natDegree_mul F.hj hn] at h₇ h₈
  have := F.dp
  have := F.dj
  exact ⟨hn,by omega,by omega,h₃⟩

theorem split_proper {a b c d : ℂ} (hf : IsCoprime (C c*X+C d) (C a*X+C b))
    (hn : C c*X+C d ≠ 0) (hd : C a*X+C b ≠ 0)
    (hp : F.P ∣ (C c*X+C d)*(C a*X+C b)) :
    (Form.mk a b c d).Proper := by
  change a*d ≠ b*c
  intro h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro h'
      simp [ha,h'] at hd
    have hc : c = 0 := (mul_eq_zero.mp (show b*c = 0 by rw [← h,ha,zero_mul])).resolve_left hb
    have hu := natDegree_le_of_dvd hp (mul_ne_zero hn hd)
    have hv := F.pos
    simp [ha,hc,← map_mul] at hu
    omega
  let z := -b/a
  have hz : a*z = -b := mul_div_cancel₀ _ ha
  have h₁ : eval z (C a*X+C b) = 0 := by simp [hz]
  have h₂ : eval z (C c*X+C d) = 0 := by
    simp only [eval_add,eval_mul,eval_C,eval_X]
    apply mul_left_cancel₀ ha
    linear_combination c*hz + h
  obtain ⟨r,s,hr⟩ := hf
  have := congrArg (eval z) hr
  simp only [eval_add,eval_mul,h₁,h₂,mul_zero,zero_add,eval_one] at this
  exact zero_ne_one this

private theorem non_diagonal {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : F.poly (C u*X) (C v) = 0 ∨ F.poly (C u) (C v*X) = 0) :
    False := by
  rcases F.avoid with hp | ⟨hp,hj⟩
  · rcases he with he|he
    · have := congrArg (eval 0) he
      simp [poly,F.hf,hp,hv] at this
    · have := congrArg (eval 0) he
      simp [poly,F.hd,hp,hu] at this
  have h : (C F.d*C u^2*X^2-F.J*C u*C v+C F.f*C v^2 = 0) ∨
      (C F.d*C u^2-F.J*C u*C v+C F.f*C v^2*X^2 = 0) := by
    rcases he with he|he
    · left
      apply (mul_eq_zero.mp _).resolve_left (X_ne_zero (R:=ℂ))
      unfold poly at he
      rw [hp] at he
      linear_combination he
    right
    apply (mul_eq_zero.mp _).resolve_left (X_ne_zero (R:=ℂ))
    unfold poly at he
    rw [hp] at he
    linear_combination he
  rcases h with h|h <;>
    have hw := congrArg (fun q : ℂ[X] => q.coeff 1) h <;>
    simp [coeff_mul_C,← map_pow,← map_mul,
      hj,hu,hv] at hw

theorem split_mixed {a b c d : ℂ} (hf : (Form.mk a b c d).Proper)
    (he : F.poly (C c*X+C d) (C a*X+C b) = 0) : (Form.mk a b c d).Mixed := by
  change a*d ≠ b*c at hf
  change (a ≠ 0 ∨ d ≠ 0) ∧ (b ≠ 0 ∨ c ≠ 0)
  constructor
  · by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have hne : b*c ≠ 0 := by simpa using Ne.symm hf
    apply non_diagonal (F:=F) (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne)
    exact .inl (by simpa using he)
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  have hne : a*d ≠ 0 := by simpa using hf
  apply non_diagonal (F:=F) (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne)
  exact .inr (by simpa using he)

end Fibre
end Directions.Biquad
