/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexSymmetricStep

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple.Layer

variable {Q : SpokeTriple} {q : ℝ} (G : Layer Q q)
include G

theorem equal_param (ht : Q.T=1) (hr : Q.r=1) :
    ∃ j : ℕ, j ≤ 1 ∧ Q.a*q^j = q-1 := by
  have hg := G.grow
  have hp := G.pos
  obtain ⟨j,_,hj⟩ := G.left_power zero_lt_one (sym_cross Q ht G.leftBase Q.right)
    (by rw [hr,one_mul]; exact hg)
  rw [div_one,hr,div_eq_iff Q.pa.ne',mul_comm] at hj
  refine ⟨j,?_,hj.symm⟩
  by_contra! h
  have hq : q < q^j := by simpa using pow_lt_pow_right₀ hg h
  have ha : Q.a * q < q-1 := hj.symm ▸ mul_lt_mul_of_pos_left hq Q.pa
  have hb : Q.a < Q.T*1*Q.r := by
    rw [ht,hr,mul_one,mul_one]
    exact (mul_lt_mul_iff_of_pos_right hp).mp (by linarith)
  obtain ⟨k,_,hk⟩ := G.diff_power Q.mid hb
  rw [ht,hr,mul_one,mul_one] at hk
  have hl : q⁻¹ < (q^k)⁻¹ := by
    rw [←hk,←one_div,div_lt_iff₀ hp]
    linarith
  have hu : (q^k)⁻¹ < 1 := hk ▸ sub_lt_self _ Q.pa
  have hs := (inv_lt_inv₀ hp (pow_pos hp k)).mp hl
  have hl' : 1 < q^k := by
    simpa only [inv_inv] using (one_lt_inv₀ (inv_pos.mpr (pow_pos hp k))).mpr hu
  exact power_gap_one hg hl' hs

theorem equal_small (ht : Q.T=1) (hr : Q.r=1) (h : q < 2) :
    q+1 ≤ q^2 ∧ (Q.F.card ≤ 2 → Q.B.card ≤ 2 → q^2 = q+1) := by
  have hg := G.grow
  have hp := G.pos
  obtain ⟨j,hj,ha⟩ := G.equal_param ht hr
  have hb : (q^j)⁻¹ ∈ Q.B := by
    interval_cases j
    · simpa only [pow_zero,inv_one] using Q.mid
    · simpa only [pow_one] using G.inv
  obtain ⟨k,hk,he⟩ := G.diff_power hb (by
    rw [ht,hr,mul_one,one_mul,←one_div,lt_div_iff₀ (pow_pos hp j)]
    linarith)
  rw [ht,hr,one_mul,mul_one] at he
  have he' : (2-q)/q^j = (q^k)⁻¹ := by
    rw [←he,div_eq_iff (pow_pos hp _).ne',sub_mul,inv_mul_cancel₀ (pow_pos hp _).ne']
    linarith
  have ht' : j+1 < k := by
    apply (pow_lt_pow_iff_right₀ hg).mp
    apply (inv_lt_inv₀ (pow_pos hp k) (pow_pos hp (j+1))).mp
    rw [←he',pow_succ,←one_div,div_lt_div_iff₀ (pow_pos hp _) (mul_pos (pow_pos hp _) hp)]
    have hh := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hg.ne')) (pow_pos hp j)
    linarith
  have hs : (2-q)/q^j ≤ (q^(j+2))⁻¹ := by
    rw [he']
    exact (inv_le_inv₀ (pow_pos hp _) (pow_pos hp _)).mpr (pow_le_pow_right₀ hg.le ht')
  rw [pow_add,←one_div,div_le_div_iff₀ (pow_pos hp _) (mul_pos (pow_pos hp _) (pow_pos hp _))] at hs
  have hq : (2-q)*q^2 ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hp j)).mp
    linarith
  constructor
  · apply (mul_le_mul_iff_of_pos_left (sub_pos.mpr hg)).mp
    linarith
  intro hF hB
  rw [show k=2 by omega,show j=0 by omega,pow_zero,div_one,←one_div,
    eq_div_iff (pow_pos hp _).ne'] at he'
  apply mul_left_cancel₀ (sub_pos.mpr hg).ne'
  linarith

theorem equal_root (ht : Q.T=1) (hr : Q.r=1) : q+1 ≤ q^2 := by
  rcases lt_or_ge q 2 with h|h
  · exact (G.equal_small ht hr h).1
  nlinarith

theorem equal_value (ht : Q.T=1) (hr : Q.r=1) {x : ℝ} (hx : x ∈ Q.A) (hk : 1 < x)
    {m : ℝ} (he : x-1 = m*(q-1)) :
    ∃ i j : ℕ, m*q^j = q^i := by
  obtain ⟨j,_,ha⟩ := G.equal_param ht hr
  obtain ⟨i,_,hi⟩ := G.left_power zero_lt_one (sym_cross Q ht hx Q.right)
    (by rw [hr,one_mul];exact hk)
  rw [hr,div_one,div_eq_iff Q.pa.ne',he,←ha] at hi
  exact ⟨i,j,mul_right_cancel₀ Q.pa.ne' (by rw [←hi];ring)⟩

theorem equal_many (ht : Q.T=1) (hr : Q.r=1) (h : 2 < Q.A.card) : q^2 = q+1 := by
  have hg := G.grow
  have hp := G.pos
  obtain ⟨i,j,he⟩ := G.equal_value ht hr (G.left.pow_mem h)
    (one_lt_pow₀ hg (by decide)) (m:=q+1) (by ring)
  have hl : q^(j+1) < q^i := by
    rw [←he,pow_succ,mul_comm]
    exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hp _)
  have hu := power_bound hg hl
  rw [show j+1+1=j+2 by omega,pow_add,←he,mul_comm (q^j)] at hu
  exact le_antisymm ((mul_le_mul_iff_of_pos_right (pow_pos hp j)).mp hu) (G.equal_root ht hr)

theorem equal_card (ht : Q.T=1) (hr : Q.r=1) : Q.A.card ≤ 3 := by
  by_contra! h
  have hp := G.pos
  have hg := G.grow
  obtain ⟨i,j,he⟩ := G.equal_value ht hr (G.left.pow_mem h)
    (one_lt_pow₀ hg (by decide)) (m:=q^2+q+1) (by ring)
  have hq := G.equal_many ht hr (by omega)
  have h₃ : q^3 = q^2+q := by linear_combination q*hq
  have h₄ : q^4 = q^3+q^2 := by linear_combination q^2*hq
  apply power_gap hg (n:=i) (m:=j+3)
  · rw [←he,pow_add,mul_comm (q^j)]
    exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hp _)
  rw [←he,show j+3+1=j+4 by omega,pow_add,mul_comm (q^j)]
  exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hp _)

theorem card_bound (ht : Q.T=1) :
    Q.A.card ≤ 4 ∧ (q^2 ≠ q+1 → Q.A.card = 2) := by
  rcases lt_trichotomy 1 Q.r with hr|hr|hr
  · exact G.skew_card ht hr
  · refine ⟨(G.equal_card ht hr.symm).trans (by decide),?_⟩
    have := G.nl
    intro hne
    by_contra! hn
    exact hne (G.equal_many ht hr.symm (by omega))
  have he : 1 < Q.rev.r := (one_lt_inv₀ Q.pr).mpr hr
  have h₂ : Q.A.card = 2 := (G.rev.skew ht he).2.2
  exact ⟨by omega,fun _ => h₂⟩

theorem regular (ht : Q.T=1) (hφ : q^2 ≠ q+1) (hδ : q^2 ≠ 2*q+1) : Q.r = 1 := by
  rcases lt_trichotomy 1 Q.r with hr|hr|hr
  · exact ((G.skew_roots ht hr).elim hφ hδ).elim
  · exact hr.symm
  have he : 1 < Q.rev.r := (one_lt_inv₀ Q.pr).mpr hr
  exact ((G.rev.skew_roots ht he).elim hφ hδ).elim

end SpokeTriple.Layer

end Directions.Critical
