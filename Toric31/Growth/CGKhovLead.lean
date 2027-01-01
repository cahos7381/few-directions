/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGKhov

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The leading term and its comparison with polynomial bounds. -/

namespace ComplexGap

namespace Khovanskii

open TaperD
open scoped Topology Pointwise

open Polynomial

variable {d e m : ℕ} {κ : ℝ} {u : ℕ → ℕ}

theorem lower_powers (h : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^e) atTop (𝓝 κ))
    (he : e<d) : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^d) atTop (𝓝 0) := by
  have hp := (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt he)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (h.div_atTop hp).congr'
  filter_upwards with n
  change (u n:ℝ)/(n:ℝ)^e/(n:ℝ)^(d-e)=_
  rw [div_div,←pow_add,Nat.add_sub_of_le he.le]

theorem leading (P : ℝ[X]) :
    Tendsto (fun n : ℕ => P.eval (n:ℝ)/(n:ℝ)^P.natDegree) atTop (𝓝 P.leadingCoeff) := by
  let f (i n : ℕ) := P.coeff i*(n:ℝ)^i/(n:ℝ)^P.natDegree
  have hi : ∀ i∈range P.natDegree,Tendsto (f i) atTop (𝓝 0) := by
    intro i hi
    have hl := mem_range.mp hi
    have hp := (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hl)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply ((tendsto_const_nhds (x:=P.coeff i)).div_atTop hp).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold f
    change _/(n:ℝ)^(P.natDegree-i)=_
    nth_rw 2 [←Nat.sub_add_cancel hl.le]
    rw [pow_add,mul_div_mul_right _ _ (by positivity)]
  have hs := tendsto_finsetSum _ hi
  simp only [sum_const_zero] at hs
  have he := hs.add (tendsto_const_nhds (x:=P.leadingCoeff))
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold f
  rw [eval_eq_sum_range,sum_range_succ,add_div,Finset.sum_div]
  rw [mul_div_cancel_right₀ _ (by positivity),coeff_natDegree]

theorem asymptotic (h : ∀ n,0<u n) (hp : ∃ P : ℝ[X], ∀ᶠ n : ℕ in atTop,
    (u n:ℝ)=P.eval (n:ℝ)) :
    ∃ d : ℕ, ∃ κ : ℝ, 0<κ ∧ Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^d) atTop (𝓝 κ) := by
  obtain ⟨P,hP⟩ := hp
  have ht : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^P.natDegree) atTop (𝓝 P.leadingCoeff) :=
    (leading P).congr' (hP.mono fun n hn => by rw [←hn])
  refine ⟨_,_,?_,ht⟩
  have hn : 0≤P.leadingCoeff := le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    (fun _ => by positivity)
  apply lt_of_le_of_ne hn
  apply Ne.symm
  apply leadingCoeff_ne_zero.mpr
  intro h0
  obtain ⟨n,hn⟩ := hP.exists
  rw [h0,eval_zero,Nat.cast_eq_zero] at hn
  exact (h n).ne' hn

theorem fixed_degree (h : ∀ n,0<u n) (hp : ∃ P : ℝ[X], ∀ᶠ n : ℕ in atTop,
    (u n:ℝ)=P.eval (n:ℝ)) (upper : ∃ C : ℕ, ∀ n : ℕ, 0<n → u n ≤ (C*n)^d)
    (lower : ∃ m : ℕ,0<m ∧ ∀ n : ℕ,n^d ≤ u (m*n)) :
    ∃ κ : ℝ, 0<κ ∧ Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^d) atTop (𝓝 κ) := by
  obtain ⟨e,κ,hκ,ht⟩ := asymptotic h hp
  rcases lt_trichotomy e d with he|rfl|he
  · obtain ⟨m,hm,hl⟩ := lower
    have hs := lower_powers ht he
    have hb : 0<1/(m:ℝ)^d := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually (gt_mem_nhds hb))
    have hn : 0<N+1 := Nat.succ_pos _
    have hc := hN (m*(N+1)) (by nlinarith)
    have hx := Nat.cast_le (α:=ℝ) |>.mpr (hl (N+1))
    rw [div_lt_div_iff₀ (by positivity) (by positivity),Nat.cast_mul,mul_pow,one_mul,
      mul_comm ((m:ℝ)^d)] at hc
    rw [Nat.cast_pow] at hx
    exact False.elim (hc.not_ge (mul_le_mul_of_nonneg_right hx (by positivity)))
  · exact ⟨κ,hκ,ht⟩
  obtain ⟨C,hC⟩ := upper
  have hz : Tendsto (fun n : ℕ => (((C*n)^d:ℕ):ℝ)/(n:ℝ)^e) atTop (𝓝 0) := by
    apply lower_powers (e:=d) (κ:=(C:ℝ)^d) _ he
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Nat.cast_pow,Nat.cast_mul,mul_pow,mul_div_cancel_right₀ _ (by positivity)]
  apply False.elim
  apply hκ.not_ge
  apply le_of_tendsto_of_tendsto ht hz
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC n hn)) (by positivity)

end Khovanskii

end ComplexGap

end Directions.Critical
