module

public import Lift30.Background.Rigidity.Escape28Velocity

/-!
# Rational affine coordinates for an integer set of crossing times
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace Directions.BandGap.Escape28.Clock

variable {x y : ℕ → ℝ} {a b : ℝ} {k : ℕ} {s : ℤ}

def RationalPoint (a b : ℝ) := ∃ u v : ℚ, a = (u:ℝ) ∧ b = (v:ℝ)

theorem meet {m n : ℤ} (hm : b = (m:ℝ)*a)
    {u v : ℚ} (hn : b-v = (n:ℝ)*(a-u)) (hne : m ≠ n) : RationalPoint a b := by
  let q : ℚ := (v-n*u)/(m-n)
  have hh : a = (q:ℝ) := by
    unfold q
    push_cast
    apply (eq_div_iff (sub_ne_zero.mpr (Int.cast_injective.ne hne))).mpr
    linarith
  exact ⟨q,m*q,hh,by push_cast; rw [hm,hh]⟩

theorem on_or_rational (hl : Integral x y) (hx : x 0 = 0) (hy : y 0 = 0)
    (hk : x k = 1) (hk' : y k = s) (i : ℕ) :
    RationalPoint (x i) (y i) ∨ y i = (s:ℝ)*x i := by
  by_cases h₀ : x i = 0
  · obtain ⟨n,hn⟩ := hl i k (by rw [h₀,hk]; norm_num)
    left
    refine ⟨0,s-n,by simp [h₀],?_⟩
    rw [hk',h₀,hk] at hn
    push_cast
    linarith
  obtain ⟨m,hm⟩ := hl i 0 (by rwa [hx])
  rw [hy,hx,sub_zero,sub_zero] at hm
  by_cases h₁ : x i = 1
  · left
    exact ⟨1,m,by simp [h₁],by push_cast; rw [hm,h₁,mul_one]⟩
  obtain ⟨n,hn⟩ := hl i k (by rwa [hk])
  rw [hk',hk] at hn
  rcases eq_or_ne m n with h|h
  · right
    rw [h] at hm
    have he : (n:ℝ) = s := by linarith
    rwa [← he]
  left
  exact meet (u := 1) (v := s) hm (by push_cast; exact hn) h

theorem rational_all (hl : Flow x y) (hx : x 0 = 0) (hy : y 0 = 0)
    (hk : x k = 1) (i : ℕ) : RationalPoint (x i) (y i) := by
  obtain ⟨s,hs⟩ := hl.lattice k 0 (by rw [hx,hk]; norm_num)
  rw [hx,hy,hk,sub_zero,sub_zero,mul_one] at hs
  have test := on_or_rational hl.lattice hx hy hk hs
  rcases test i with h|h
  · exact h
  obtain ⟨B,_,hb⟩ := hl.bound
  obtain ⟨j,hj⟩ := (hl.escape.eventually (eventually_gt_atTop (|(s:ℝ)| * B))).exists
  have ho : y j ≠ (s:ℝ)*x j := by
    intro he
    have hv := mul_le_mul_of_nonneg_left (hb j).1 (abs_nonneg (s:ℝ))
    rw [← abs_mul,← he] at hv
    exact hj.not_ge hv
  obtain ⟨u,v,hu,hv⟩ := (test j).resolve_right ho
  rcases eq_or_ne (x i) (x j) with he|he
  · exact ⟨u,s*u,he.trans hu,by push_cast; rw [h,he,hu]⟩
  obtain ⟨n,hn⟩ := hl.lattice i j he
  have hne : s ≠ n := by
    rintro rfl
    apply ho
    linarith
  rw [hu,hv] at hn
  exact meet h hn hne

theorem Flow.rational (h : Flow x y) :
    ∃ a b : ℕ → ℚ, Flow (fun i => a i) (fun i => b i) := by
  obtain ⟨δ,hd,hh⟩ := h.spread.late {x 0}
  obtain ⟨k,hk⟩ := hh.exists
  have hr : x k-x 0 ≠ 0 := abs_pos.mp (hd.trans_le (hk _ (mem_singleton_self _)))
  have hm := h.move (x 0) (y 0) hr
  choose a b ha hb using rational_all hm (by simp) (by simp) (k := k) (by exact div_self hr)
  rw [funext ha,funext hb] at hm
  exact ⟨a,b,hm⟩

end Directions.BandGap.Escape28.Clock
