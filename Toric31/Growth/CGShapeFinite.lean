/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeTile

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The finite block estimate under a common polynomial bound for the relevant powers. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open Real Two

variable {D d r j n M k u l : ℕ} {q : Fin D → ℂˣ} {S : Finset Chart} {W : Finset ℂ}
  {β a K κ : ℝ}

theorem fits (hd : 1≤d) (hn : 1≤n) (hk : 1≤k) (hK : 1≤K) (hu : 1≤u) (hl : 1≤l)
    (hsize : (u:ℝ) ≤ K*(n:ℝ)^d) (hB : log l ≤ a*(n:ℝ)^d*log (K*n))
    (h : major d a 0 K n ≤ log k) : u*l*n^2 ≤ k := by
  have hp : 0<K := by linarith
  have h₁ : (u:ℝ) ≤ (K*n)^d := by
    rw [mul_pow]
    exact hsize.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hK (show d≠0 by omega)) (by positivity))
  have h₂ := log_le_log (by positivity) h₁
  rw [log_pow] at h₂
  have h₃ : log (n:ℝ)≤log (K*n) :=
    log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hK)
  have hx : 0<(u:ℝ)*l*n^2 := by positivity
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  rw [←log_le_log_iff hx (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  norm_num
  unfold major at h
  rw [add_zero] at h
  linarith only [h,h₂,h₃,hB,pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) d]

def width (A : Data S q r) (C : Cover q β) (M : ℕ) := A.c*C.width*M^2

theorem finite (A : Data S q r) (C : Cover q β) (ha : Allowed S q)
    (hd : 1≤d) (hM : 1≤M) (hn : 1≤n) (hw : W.card≤k) (hk : 1≤k)
    (hκ : 0<κ) (hK : 1≤K) (h₁ : volume d κ M≤K) (h₂ : (width A C M:ℝ)≤K)
    (hp : (n:ℝ)*(size q (j+1)-size q j) ≤ price d M * size q j)
    (hs : size q (j+(A.m+1+C.offset)) ≤ volume d κ M*(n:ℝ)^d)
    (h : major d (r*β*volume d κ M) 0 K n ≤ log k) :
    ∃ X : Finset ℂ, W⊆X ∧ X.card=k ∧ ((joint S X).card:ℝ)/k ≤
      (price d M+S.card/((M:ℝ)^2)+S.card*((W.card:ℝ)+1)/n)/n := by
  have hM' : 1≤M^2 := one_le_pow₀ hM
  obtain ⟨B,h₀,hb,hi⟩ := seed A C j (Nat.mul_pos hM' hn)
  have hp₁ := card_pos.mpr ⟨_,Wulff.one q j⟩
  have hp₂ := card_pos.mpr ⟨_,h₀⟩
  have hp₃ : 0≤price d M := by unfold price;positivity
  have hβ := C.nonneg
  have hV : 0<volume d κ M := by unfold volume;positivity
  rw [←Nat.cast_pow]
  apply Shape.fill S hn (Nat.mul_pos hp₁ hp₂) (by positivity) hw _
    (Shape.many ha hi h₀ hM' hp)
  apply fits hd hn hk hK hp₁ hp₂ _ _ h
  · apply (size_mono q (Nat.le_add_right j (A.m+1+C.offset))).trans
    exact hs.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  apply hb.trans
  rw [show A.m+(j+1)+C.offset=j+(A.m+1+C.offset) by omega]
  apply mul_le_mul _ _ (log_natCast_nonneg _) (by positivity)
  · rw [mul_assoc _ _ ((n:ℝ)^d)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hc := A.pos
  have hc' := C.pos
  apply log_le_log (by positivity)
  rw [←Nat.mul_assoc,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end Shape

end ComplexGap

end Directions.Critical
