/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperCap

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Taper

/-! Explicit scale choice. Put L=log k and s=ceil(log L). We use
only elementary logarithmic inequalities in this inversion. -/

open Real

variable {L l n s : ℝ}

theorem fourth (hL : 0<L) (hl : 16≤log L) : (log L)^4 ≤ L := by
  let x := log L
  have hx : 0<x := by unfold x;linarith
  have hh := log_le_sub_one_of_pos (show 0 < x/(2:ℝ)^3 by positivity)
  rw [log_div hx.ne' (by positivity),log_pow] at hh
  norm_num at hh
  apply (log_le_log_iff (by positivity) hL).mp
  rw [log_pow]
  norm_num
  change 4 * log x ≤ x
  change 16≤x at hl
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem coefficient (hL : 0<L) (hl : 16≤log L)
    (hn : 1≤n) (hs : log L≤s) (hs' : s≤log L+1)
    (h : n*(log (n*(s+1))-1) ≤ L) :
    n≤L ∧ log (n*(s+1))-1 ≤ log L-1+4/log L := by
  have hs₀ : 0<s := by linarith
  have hn₀ : 0<n := by linarith
  have hl₀ : 0<log L := by linarith
  by_cases hu : n*(s+1)≤L
  · exact ⟨(by nlinarith only [hu,mul_nonneg hn₀.le hs₀.le]),
      by linarith [log_le_log (by positivity) hu,show 0<4/log L by positivity]⟩
  have ht : n*(log L-1) ≤ L := (mul_le_mul_of_nonneg_left
    (sub_le_sub (log_le_log hL (le_of_not_ge hu)) (le_refl (1:ℝ))) hn₀.le).trans h
  have hm : 0<log L-1 := by linarith
  have hv : s+1 ≤ (log L-1)*(1+4/log L) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hs' hl₀.le]
  have hw : n*(s+1)/L ≤ 1+4/log L := by
    rw [div_le_iff₀ hL,mul_comm (1+4/log L)]
    apply (mul_le_mul_of_nonneg_left hv hn₀.le).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hx := log_le_sub_one_of_pos (show 0<n*(s+1)/L by positivity)
  rw [log_div (by positivity) hL.ne'] at hx
  exact ⟨(le_trans (by nlinarith : n≤n*(log L-1)) ht),by linarith⟩

theorem scale_length (hl : 16≤l) (hs : l≤s) (hn : 1≤n)
    (hb : l^4≤L) (hu : L≤n*(l-1+4/l)+6*l) :
    l^2≤n ∧ rate s n*L ≤ l+15/l := by
  have hl₀ : 0<l := by linarith
  have hn₀ : 0<n := by linarith
  have hs₀ : 0<s := by linarith
  have he : 4/l≤1 := (div_le_one hl₀).mpr (by linarith)
  have hn' : l^2 ≤ n := by
    apply le_of_mul_le_mul_right _ hl₀
    have hx : 6*l+l^3 ≤ l^4 := by
      have h₁ : 6*l≤l^3 := by nlinarith [mul_le_mul_of_nonneg_left hl hl₀.le,
        mul_le_mul_of_nonneg_left hl (show 0≤l^2 by positivity)]
      linarith [mul_le_mul_of_nonneg_right hl (show 0≤l^3 by positivity)]
    linarith only [hb,hu,hx,mul_le_mul_of_nonneg_left he hn₀.le]
  have hv : L/n ≤ l-1+10/l := by
    rw [div_le_iff₀ hn₀]
    have h' : 6*l ≤ 6/l*n := by field_simp;linarith
    simp only [div_eq_mul_inv] at hu h' ⊢
    linarith
  have hw : L/n≤l := by linarith [(div_le_one hl₀).mpr (by linarith : (10:ℝ)≤l)]
  have hg : (L/n)/s≤1 := (div_le_one hs₀).mpr (hw.trans hs)
  have hh : 5*(L/n)/n≤5/l := by
    rw [div_le_div_iff₀ hn₀ hl₀]
    linarith only [hn',mul_le_mul_of_nonneg_right hw hl₀.le]
  refine ⟨hn',?_⟩
  rw [show rate s n*L=L/n+(L/n)/s+5*(L/n)/n by unfold rate;ring]
  simp only [div_eq_mul_inv] at hv hg hh ⊢
  linarith only [hv,hg,hh]

theorem inversion (hL : 0<L) (hl : 16≤log L)
    (hn : 1≤n) (hs : log L≤s) (hs' : s≤log L+1)
    (h : n*(log (n*(s+1))-1) ≤ L)
    (h' : L≤(n+1)*(log (n*(s+1))-1)+7+4*log n) :
    2≤n ∧ rate s n*L ≤ log L+15/log L := by
  obtain ⟨hn',hc⟩ := coefficient hL hl hn hs hs' h
  have he := log_le_log (by linarith : 0<n) hn'
  have hu := mul_le_mul_of_nonneg_left hc (by linarith : 0≤n)
  have hr := (div_le_one (by linarith : 0<log L)).mpr (by linarith : (4:ℝ)≤log L)
  obtain ⟨h₁,h₂⟩ := scale_length hl hs hn (fourth hL hl)
    (by linarith)
  exact ⟨by nlinarith, h₂⟩

theorem choose {k : ℕ} (hk : 2≤k) (hl : 16≤log (log k)) :
    ∃ s n : ℕ, 1≤s ∧ 2≤n ∧ n^n≤cap s n ∧ n^3*cap s n≤k ∧
      rate s n*log k ≤ log (log k)+15/log (log k) := by
  let s := ⌈log (log k)⌉₊
  have hs : log (log k)≤s := Nat.le_ceil _
  have hs' : (s:ℝ)≤log (log k)+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hL := log_pos (show 1<(k:ℝ) by exact_mod_cast (show 1<k by omega))
  have h₁ : 1≤s := by exact_mod_cast (show (1:ℝ)≤s by linarith)
  have hc : cap s 1≤k := by
    have ht : (s:ℝ)+1≤k := by
      linarith [log_le_sub_one_of_pos hL,log_le_sub_one_of_pos (show 0<(k:ℝ) by positivity)]
    simpa [cap] using (show s+1≤k by exact_mod_cast ht)
  obtain ⟨n,hn,hk',hk''⟩ := Fill.maximal (cap s) (cap_pos s) hk hc
  obtain ⟨hu,hv⟩ := sandwich s hn hk hk' hk''
  obtain ⟨hn',hr⟩ := inversion hL hl (show 1≤(n:ℝ) by exact_mod_cast hn) hs hs' hu hv
  exact ⟨s,n,h₁,by exact_mod_cast hn',period_cap (by linarith) hn,hk',hr⟩

theorem explicit {k : ℕ} {q : ℂ} (hq : q≠0) (hk : 2≤k) (hl : 16≤log (log k)) :
    ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
      ((1+(Tail.joint A q).card:ℕ):ℝ)*log k ≤
        (k:ℝ)*(log (log k)+15/log (log k)) := by
  obtain ⟨s,n,hs,hn,hv,hsz,hr⟩ := choose hk hl
  obtain ⟨A,h₀,h₁,ha,he⟩ := finite hq hs hn hv hk hsz
  refine ⟨A,h₀,h₁,ha,(mul_le_mul_of_nonneg_right he (log_natCast_nonneg k)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

theorem large (z : ℝ) : ∀ᶠ k : ℕ in atTop, z ≤ log (log k) :=
  (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_ge_atTop z)

end Directions.Critical.ComplexGap.Taper
