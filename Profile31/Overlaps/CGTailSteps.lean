/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailMatch

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! The last w steps improve the triangular profile.
We count one quarter of the selected long-fibre endpoints at each step. -/

open Fibres

variable {A R B U : Finset ℂ} {q : ℂ} {M e i j k b c b' n p w : ℕ} {f : ℂ → ℂ}

def extra (n w i p : ℕ) : ℝ := ((i-(n+1-w):ℕ):ℝ)*p/4

theorem step (hk : k < (n+1)*e) (hw : w ≤ n) (hwp : 2*w*e ≤ M*p)
    (hm : 1 ≤ M) (hp : p ≤ e) (hi : i < n)
    (hb : (k:ℝ)-i*e+extra n w i p ≤ b)
    (hc : M*c ≤ b) (hb' : b ≤ b'+e) (ht : b+p ≤ b'+e+c) :
    (k:ℝ)-((i:ℝ)+1)*e+extra n w (i+1) p ≤ b' := by
  have hr : (b:ℝ) ≤ b'+e := by exact_mod_cast hb'
  by_cases hj : i < n+1-w
  · have he : extra n w (i+1) p=extra n w i p := by
      simp only [extra,Nat.sub_eq_zero_of_le (show i+1 ≤ n+1-w by omega),
        Nat.sub_eq_zero_of_le hj.le]
    linarith only [hb,hr,he]
  have he : extra n w (i+1) p=extra n w i p+p/4 := by
    unfold extra
    rw [show i+1-(n+1-w)=i-(n+1-w)+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  have h₁ : (k:ℝ) < ((n:ℝ)+1)*e := by exact_mod_cast hk
  have h₂ : (2:ℝ)*w*e ≤ M*p := by exact_mod_cast hwp
  have h₃ : (n:ℝ)+1 ≤ (w:ℝ)+i := by exact_mod_cast (show n+1 ≤ w+i by omega)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) e)
  have h₅ : (w:ℝ)*p ≤ w*e := by gcongr
  have h₆ : extra n w i p ≤ (w:ℝ)*p/4 := by
    unfold extra
    gcongr
    omega
  have hu : (k:ℝ)-i*e+extra n w i p ≤ 3/4*(M:ℝ)*p := by
    linarith only [h₁,h₂,h₄,h₅,h₆,mul_nonneg (Nat.cast_nonneg (α:=ℝ) M)
      (Nat.cast_nonneg (α:=ℝ) p)]
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have hc' : (M:ℝ)*c ≤ b := by exact_mod_cast hc
  have ht' : (b:ℝ)+p ≤ (b':ℝ)+e+c := by exact_mod_cast ht
  have hm₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hm')
  have hm₂ := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg M)
  rw [he]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm')
  linarith only [hm₁,hm₂,hc',hu]

theorem forward (hq : q≠0) (hr : Reps A R) (he : (joint A q).card ≤ e)
    (hk : A.card < (n+1)*e) (hw : w ≤ n) (hwp : 2*w*e ≤ M*(long A R M).card)
    (hm : 1 ≤ M) (hi : i ≤ n) :
    ∃ U f, Track A A q i U f ∧
      (A.card:ℝ)-i*e+extra n w i (long A R M).card ≤ U.card := by
  induction i with
  | zero => exact ⟨A,id,initial A q,by simp [extra]⟩
  | succ i ih =>
    obtain ⟨U,f,h,hb⟩ := ih (by omega)
    obtain ⟨V,g,c,hg,hc,hb',ht⟩ := h.advance hq hr he M
    refine ⟨V,g,hg,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact step hk hw hwp hm (hr.long_bound he _) hi hb hc hb' ht

end Directions.Critical.ComplexGap.Tail
