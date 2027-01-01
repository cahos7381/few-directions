/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseRecover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Central ranks and the two large calibration intervals
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


def low (a n : ℕ) := a+n/4
def high (a n : ℕ) := a+n-n/4

structure Center (a n b m : ℕ) (τ : ℝ) : Prop where
  size : 16 ≤ n
  pos : 0 < m
  ratio : (m:ℝ)/n = τ
  tiny : τ ≤ 1/100
  left : n+6*low a n ≤ 6*b
  right : n+6*(b+m) ≤ 6*high a n

theorem center_of_large (hz : 100 ≤ z) (hm : 0 < m) (a : ℕ) :
    Center a ((2*z+1)*m) (a+z*m) m (1/(2*(z:ℝ)+1)) := by
  have h₁ : 100*m ≤ z*m := Nat.mul_le_mul_right _ hz
  have h₂ : ((2*z:ℕ)+1)*m = 2*(z*m)+m := by ring
  have h₃ : (100:ℝ) ≤ z := by exact_mod_cast hz
  have h₄ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨by omega,hm,?_,?_,?_,?_⟩
  · push_cast
    field_simp
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<100)]
    linarith
  · unfold low;omega
  unfold high;omega

theorem low_high (a n : ℕ) :
    a ≤ low a n ∧ low a n ≤ high a n ∧ high a n ≤ a+n := by
  unfold low high
  omega

theorem Center.left_le (h : Center a n b m τ) : low a n ≤ b := by
  have := h.left
  omega

theorem Center.right_le (h : Center a n b m τ) : b+m ≤ high a n := by
  have := h.right
  omega

theorem Center.inside (h : Center a n b m τ) : Inside a n b m :=
  ⟨(low_high a n).1.trans h.left_le,h.right_le.trans (low_high a n).2.2⟩

theorem Center.pos_n (h : Center a n b m τ) : 0 < n := by have := h.size;omega

theorem Center.pos_ratio (h : Center a n b m τ) : 0 < τ := by
  rw [←h.ratio]
  exact div_pos (Nat.cast_pos.mpr h.pos) (Nat.cast_pos.mpr h.pos_n)

theorem Center.small_error (h : Center a n b m τ) : τ^2/4 ≤ τ := by
  nlinarith only [h.tiny,h.pos_ratio]

theorem Center.interior (h : Center a n b m τ)
    (hf : T.Fine a n δ) (hδ : δ ≤ τ^2/4) :
    Interior (cdf T.f a n) (T.f (low a n)) (T.f (high a n))
      (T.f b) (T.f (b+m)) τ := by
  obtain ⟨hl,h₀,hr⟩ := low_high a n
  have hb := h.inside
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.pos_n
  have hd := (hδ.trans h.small_error).trans h.tiny
  have h₁ := cdf_rank hf hl (h₀.trans hr) h.pos_n
  have h₂ := cdf_rank hf hb.left ((Nat.le_add_right b m).trans hb.right) h.pos_n
  have h₃ := cdf_rank hf (hb.left.trans (Nat.le_add_right b m)) hb.right h.pos_n
  have h₄ := cdf_rank hf (hl.trans h₀) hr h.pos_n
  have ha : ((b:ℝ)-a)/n - ((low a n:ℝ)-a)/n ≥ 1/6 := by
    rw [←sub_div,ge_iff_le,le_div_iff₀ hn]
    have hh : (n:ℝ)+6*low a n ≤ 6*b := by exact_mod_cast h.left
    linarith
  have hh : ((high a n:ℝ)-a)/n - (((b+m:ℕ):ℝ)-a)/n ≥ 1/6 := by
    rw [←sub_div,ge_iff_le,le_div_iff₀ hn]
    have hh : (n:ℝ)+6*((b+m:ℕ):ℝ) ≤ 6*high a n := by exact_mod_cast h.right
    linarith
  have ht : (((b+m:ℕ):ℝ)-a)/n-((b:ℝ)-a)/n=τ := by
    rw [←sub_div,Nat.cast_add,show (b:ℝ)+m-a-(b-a)=m by ring,h.ratio]
  refine ⟨cdf_mono ..,T.mono h.left_le,T.mono (Nat.le_add_right ..),
    T.mono h.right_le,?_,?_,?_,h.pos_ratio,h.tiny.trans (by norm_num)⟩
  · unfold inc
    linarith only [h₂.1,h₃.2,ht,hδ,h.small_error]
  · unfold inc
    linarith only [h₁.2,h₂.1,ha,hd]
  unfold inc
  linarith only [h₃.2,h₄.1,hh,hd]

structure Frame (f : ℕ → ℝ) (a n : ℕ) (σ : ℝ) : Prop where
  positive : 0 < span f a n
  left : σ*span f a n < f (low a n)-f a
  right : σ*span f a n < f (a+n)-f (high a n)
  width : f (high a n)-f (low a n) ≤ span f a n

theorem Center.frame (h : Center a n b m τ) (hf : Monotone f)
    (hs : Spread f a n (τ^2/4) σ) (hσ : 0 < σ) : Frame f a n σ := by
  have ht : τ^2/4 ≤ 1/8 := h.small_error.trans (h.tiny.trans (by norm_num))
  have hh (x y : ℕ) (ha : a ≤ x) (hy : y ≤ a+n) (hg : 8*x+n ≤ 8*y) :
      σ*span f a n < f y-f x := by
    have h₁ : 8*(x:ℝ)+n ≤ 8*y := by exact_mod_cast hg
    exact hs _ _ ha (by omega) hy
      (by linarith only [h₁,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)])
  have hn := h.size
  have h₁ := hh (a+n/8) (a+7*n/8) (by omega) (by omega) (by omega)
  have h₂ := hh a (low a n) le_rfl (by unfold low;omega) (by unfold low;omega)
  have h₃ := hh (high a n) (a+n) (by unfold high;omega) le_rfl (by unfold high;omega)
  have h₄ : 0 ≤ span f a n := sub_nonneg.mpr (hf (by omega : a+n/8 ≤ a+7*n/8))
  exact ⟨(mul_nonneg hσ.le h₄).trans_lt h₁,h₂,h₃,
    sub_le_sub (hf (by unfold high;omega)) (hf (by unfold low;omega))⟩

theorem Center.width (h : Center a n b m τ) (hf : Monotone f)
    (hF : Frame f a n σ) : f (b+m)-f b ≤ span f a n :=
  (sub_le_sub (hf h.right_le) (hf h.left_le)).trans hF.width

theorem Center.central_pos (h : Center a n b m τ) (hs : Spread f a n (τ^2/4) σ)
    (hF : Frame f a n σ) (hσ : 0 < σ) : f b < f (b+m) := by
  have he : τ^2/4*n ≤ ((b+m:ℕ):ℝ)-b := by
    rw [Nat.cast_add,add_sub_cancel_left]
    exact (le_div_iff₀ (Nat.cast_pos.mpr h.pos_n)).mp (h.small_error.trans h.ratio.ge)
  have hh := hs b (b+m) h.inside.left (Nat.le_add_right ..) h.inside.right he
  exact sub_pos.mp ((mul_pos hσ hF.positive).trans hh)

end Coarse

end Directions.BandGap.Lift.Polar
