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

variable {Q : SpokeTriple} {q x : ℝ} (G : Layer Q q)
theorem sym_cross (Q : SpokeTriple) (ht : Q.T=1) {u v : ℝ} (hu : u ∈ Q.A) (hv : v ∈ Q.F) :
    code (u • Q.x + v • Q.z) ∈ Q.D := by
  have h := (Q.cross _ hu _ hv).1
  rwa [ht,one_smul] at h

include G

theorem skew_power (ht : Q.T=1) (hr : 1 < Q.r) (hx : x ∈ Q.F) :
    ∃ n : ℕ, ((Q.a+1)*x-1)/Q.a = q^n := by
  have ha := (Q.symmetric ht).resolve_left hr.ne'
  rw [abs_of_pos (sub_pos.mpr hr)] at ha
  have h : 1 < x*Q.r := hr.trans_le (le_mul_of_one_le_left Q.pr.le (Q.upper _ hx))
  obtain ⟨n,_,hn⟩ := G.right_power zero_lt_one (sym_cross Q ht Q.left hx) h
  rw [div_one,mul_comm x] at hn
  exact ⟨n,by rwa [show Q.a+1=Q.r by linarith]⟩

theorem skew (ht : Q.T=1) (hr : 1 < Q.r) :
    Q.a = q⁻¹ ∧ Q.r = 1+q⁻¹ ∧ Q.F.card = 2 := by
  have ha := (Q.symmetric ht).resolve_left hr.ne'
  rw [abs_of_pos (sub_pos.mpr hr)] at ha
  obtain ⟨n,hn⟩ := G.skew_power ht hr G.rightBase
  have he := G.step_parameter (by rw [ht,one_mul];linarith) hn
  refine ⟨he,by linarith,?_⟩
  have hc := G.nr
  by_contra! h
  obtain ⟨k,hk⟩ := G.skew_power ht hr (G.right.pow_mem (show 2 < Q.F.card by omega))
  exact G.step_stop he hk

theorem skew_roots (ht : Q.T=1) (hr : 1 < Q.r) :
    q^2 = q+1 ∨ q^2 = 2*q+1 := by
  obtain ⟨ha,hr',_⟩ := G.skew ht hr
  have hp := G.pos
  have hd := sym_cross Q ht G.leftBase Q.right
  rcases lt_trichotomy q Q.r with h|h|h
  · have he := Q.sum_right_bound hp hd (by rw [one_mul]; exact h)
    rw [one_mul] at he
    have := div_lt_self Q.pr G.grow
    linarith
  · left
    have he : q = 1+q⁻¹ := h.trans hr'
    field_simp at he
    linarith
  obtain ⟨n,_,hn⟩ := G.left_power zero_lt_one hd (by rw [one_mul];exact h)
  have hv : q^n = q^2-q-1 := by
    rw [←hn,div_one,ha,hr']
    field_simp
    ring
  have hl : n < 2 := (pow_lt_pow_iff_right₀ G.grow).mp (by rw [hv];linarith)
  interval_cases n
  · rw [pow_zero] at hv
    have h₂ : q = 2 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ (show q+1 ≠ 0 by linarith)
      linarith
    have hg := G.grow
    rw [h₂] at ha hr'
    obtain ⟨k,_,hk⟩ := G.other_power Q.mid (by rw [ha,ht];norm_num)
    rw [ht,ha,hr'] at hk
    exact (power_gap hg (m:=1) (n:=k) (by rw [←hk,h₂];norm_num)
      (by rw [←hk,h₂];norm_num)).elim
  · rw [pow_one] at hv
    right
    linarith

theorem skew_left_bound (ht : Q.T=1) (hr : 1 < Q.r) {n : ℕ}
    (hn : n < Q.A.card) (hs : 1 < n) : ∃ k : ℕ, q^(n+1)-q-1 = q^k := by
  obtain ⟨ha,hr',_⟩ := G.skew ht hr
  have hp := G.pos
  have hg := G.grow
  have hl : q < q^n := by simpa using (pow_lt_pow_right₀ hg hs)
  have hq : Q.r ≤ q := by
    rw [hr',←le_sub_iff_add_le',←one_div,div_le_iff₀ hp]
    rcases G.skew_roots ht hr with h|h <;> linarith
  obtain ⟨k,_,hk⟩ := G.left_power zero_lt_one (sym_cross Q ht (G.left.pow_mem hn) Q.right)
    (by rw [one_mul]; exact hq.trans_lt hl)
  refine ⟨k,?_⟩
  rw [←hk,hr',ha,pow_succ,div_one]
  field_simp
  ring

theorem skew_card (ht : Q.T=1) (hr : 1 < Q.r) :
    Q.A.card ≤ 4 ∧ (q^2 ≠ q+1 → Q.A.card = 2) := by
  have hp := G.pos
  have hg := G.grow
  have ht' (h : q^2 = 2*q+1) : Q.A.card = 2 := by
    have hn := G.nl
    by_contra! h'
    obtain ⟨k,hk⟩ := G.skew_left_bound ht hr (n:=2) (by omega) (by decide)
    have he : q^3 = 2*q^2+q := by linear_combination q*h
    exact power_gap hg (m:=2) (n:=k) (by rw [←hk]; norm_num;linarith)
      (by rw [←hk];norm_num;linarith)
  rcases G.skew_roots ht hr with h|h
  · refine ⟨?_,fun hn => (hn h).elim⟩
    by_contra! hv
    obtain ⟨k,hk⟩ := G.skew_left_bound ht hr hv (by decide)
    have e₃ : q^3 = q^2+q := by linear_combination q*h
    have e₅ : q^5 = q^4+q^3 := by linear_combination q^3*h
    exact power_gap hg (m:=4) (n:=k) (by rw [←hk];norm_num;linarith)
      (by rw [←hk];norm_num;linarith)
  · exact ⟨by rw [ht' h];omega,fun _ => ht' h⟩

end SpokeTriple.Layer

end Directions.Critical
