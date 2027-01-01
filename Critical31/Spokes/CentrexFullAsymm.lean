/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexPowerStep

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple.Layer

variable {Q : SpokeTriple} {q : ℝ} (G : Layer Q q)
include G

theorem not_high (ht : 1 < Q.T) (hr : Q.r = Q.T) (ha : Q.a = Q.T^2-1) : False := by
  have h₁ : code ((Q.T*q) • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
    rw [←smul_smul]
    exact (Q.cross _ G.leftBase _ Q.right).2
  have h₂ : code (Q.T • Q.x + q • Q.z) ∈ Q.D := by
    simpa only [one_smul] using (Q.cross _ Q.left _ G.rightBase).2
  obtain ⟨i,_,hi⟩ := G.left_power zero_lt_one h₁
    (by rw [one_mul,hr]; exact lt_mul_of_one_lt_right Q.s0 G.grow)
  obtain ⟨j,_,hj⟩ := G.right_power Q.s0 h₂
    (by rw [hr]; exact lt_mul_of_one_lt_left Q.s0 G.grow)
  rw [hr,div_one] at hi
  rw [hr,mul_div_cancel_right₀ _ Q.s0.ne'] at hj
  have he : q^i = Q.T*q^j := by rw [←hi,←hj]; ring
  have hq : Q.T^2 ≤ q := by
    have := one_le_pow₀ G.grow.le (n:=j)
    rw [←hj,one_le_div Q.pa,ha] at this
    linarith
  have hlt : q^j < q^i := he.symm ▸ lt_mul_of_one_lt_left (pow_pos G.pos _) ht
  have hk := power_bound G.grow hlt
  rw [he,pow_succ,mul_comm Q.T] at hk
  have := (mul_le_mul_iff_of_pos_left (pow_pos G.pos j)).mp hk
  nlinarith

theorem asymm_equal (ht : 1 < Q.T) : Q.r = 1 ∧ Q.a = Q.T-1 := by
  rcases Q.asymmetric ht with ⟨hr,ha⟩|h|⟨hr,ha⟩
  · have hrev : Q.rev.r = Q.rev.T := by
      change Q.r⁻¹ = Q.T
      rw [hr,inv_inv]
    have harev : Q.rev.a = Q.rev.T^2-1 := by
      change Q.a / Q.r = Q.T^2-1
      rw [hr,ha]
      have := Q.s0
      field_simp
    exact (G.rev.not_high ht hrev harev).elim
  · exact h
  · exact (G.not_high ht hr ha).elim

theorem asymm_power (ht : 1 < Q.T) {x : ℝ} (hx : x ∈ Q.A) :
    ∃ n : ℕ, ((Q.a+1)*x-1)/Q.a = q^n := by
  obtain ⟨hr,ha⟩ := G.asymm_equal ht
  have hd : code ((Q.T*x) • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
    rw [←smul_smul]
    exact (Q.cross _ hx _ Q.right).2
  have hl : 1 < Q.T*x := ht.trans_le (le_mul_of_one_le_right Q.s0.le (Q.lower _ hx))
  obtain ⟨i,_,hi⟩ := G.left_power zero_lt_one hd (by rw [hr,one_mul];exact hl)
  rw [div_one,hr,←show Q.a+1=Q.T by linarith] at hi
  exact ⟨i,hi⟩

theorem asymm_double (ht : 1 < Q.T) :
    Q.r = 1 ∧ Q.a = q⁻¹ ∧ Q.A.card = 2 := by
  obtain ⟨hr,ha⟩ := G.asymm_equal ht
  obtain ⟨i,hi⟩ := G.asymm_power ht G.leftBase
  have he := G.step_parameter (by rw [hr,ha]; ring) hi
  refine ⟨hr,he,?_⟩
  have hn := G.nl
  by_contra! h
  have hq := G.left.pow_mem (show 2 < Q.A.card by omega)
  obtain ⟨j,hj⟩ := G.asymm_power ht hq
  exact G.step_stop he hj

end SpokeTriple.Layer

end Directions.Critical
