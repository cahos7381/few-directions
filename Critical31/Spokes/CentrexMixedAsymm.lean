/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexSingle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ}

theorem B_of_d_eq_one (h : C.d i = 1) : C.B i = {1} := by
  ext b
  rw [C.mem_B,C.M_of_d_eq_one h,mul_one,C.A_of_d_eq_one h]

theorem three_weight (hs : C.s=3) (i : ℤ) {k : ℕ}
    (h₀ : C.d i ≤ k) (h₁ : C.d (i+1) ≤ k) (h₂ : C.d (i+2) ≤ k) : C.weight ≤ 3*k := by
  rw [←hs]
  apply C.weight_le
  intro j
  obtain ⟨n,hn⟩ := C.d_cover i j
  rw [←hn]
  clear hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hl : n < 3
    · interval_cases n
      · simpa using h₀
      · simpa using h₁
      · simpa using h₂
    rw [show i + (n:ℤ) = i + ((n-3:ℕ):ℤ) + C.s by omega, C.d_period]
    exact ih _ (by omega)

theorem mixed_asymm_local (hs : 3 ≤ C.s) (ht : 1 < C.T)
    (hd : 1 < C.d i) (hu : C.d (i+1) = 1) :
    C.s = 3 ∧ C.d i = 2 ∧ C.d (i+2) = 1 ∧ C.T^2 = 2 := by
  let Q := C.triple hs i
  have hb := C.B_of_d_eq_one hu
  obtain ⟨hT,h₀⟩ : C.T^2=2 ∧ C.d i=2 := Q.mid_left_finish ht hb hd
  have h₂ : C.d (i+2) = 1 := Q.mid_right_single ht hb hd
  refine ⟨?_,h₀,h₂,hT⟩
  by_contra! hn
  have hq : Q.a = 1 := by
    have he : Q.a = C.T^2-1 := (Q.mid_left_large ht hb hd).2
    rw [he,hT]
    norm_num
  have h₁ : C.p (i+2) = (-Q.r) • C.p i + C.p (i+1) := by
    have he : C.p (i+2) = (-Q.r) • C.p i + Q.a • (C.M (i+1) • C.p (i+1)) := Q.eq
    rwa [C.M_of_d_eq_one hu,hq,one_smul,one_smul] at he
  obtain ⟨r,a,_,_,he,hc⟩ := C.triple_asymm hs ht (i+1)
  have har : a ≤ r := by
    rcases hc with ⟨hr,ha⟩|⟨hr,ha⟩|⟨hr,ha⟩
    · rw [hr,ha]
      have htp := zero_lt_one.trans ht
      field_simp
      linarith
    · rw [hr,ha]
      nlinarith
    · rw [hr,ha]
      linarith
  rw [show i+1+1=i+2 by omega,C.M_of_d_eq_one h₂,one_smul,h₁] at he
  have hg := C.order i (i+1+2) (by omega) (by omega)
  rw [he,det_add_right,det_smul_right,det_smul_right,det_add_right,det_smul_right,det_self] at hg
  linarith [mul_le_mul_of_nonneg_right har (C.adj_pos i).le]

theorem mixed_asymm_bound (hs : 3 ≤ C.s) (ht : 1 < C.T)
    (hd : ∃ i : ℤ, 1 < C.d i) (hu : ∃ j : ℤ, C.d j = 1) : C.weight ≤ 6 := by
  obtain ⟨i,hi,hj⟩ := C.mixed_start hd hu
  obtain ⟨h₃,h₀,h₂,_⟩ := C.mixed_asymm_local hs ht hi hj
  exact C.three_weight h₃ i h₀.le (by omega) (by omega)

end IndexedSpokes

end Directions.Critical
