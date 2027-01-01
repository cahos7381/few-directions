/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseTransport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Choosing two anchors with one short, nonzero shift
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


theorem mesh_identity (f : ℕ → ℝ) (b U w : ℕ) :
    (∑ j ∈ range U, (f (b+j*w+w)-f (b+j*w))) = f (b+U*w)-f b := by
  induction U with
  | zero => simp
  | succ U ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,←add_assoc]
    ring

theorem small_mesh (h : Center a n b m τ) (hf : Monotone f) (hF : Frame f a n σ)
    (hU : 0 < U) (hu : 1 ≤ U*σ) (hw : U*w ≤ m) :
    ∃ i, b ≤ i ∧ i+w ≤ b+m ∧ f (i+w)-f i ≤ σ*span f a n := by
  have hs : (∑ j ∈ range U, (f (b+j*w+w)-f (b+j*w))) ≤
      ∑ _j ∈ range U, σ*span f a n := by
    rw [mesh_identity,sum_const,card_range,nsmul_eq_mul,←mul_assoc]
    exact (sub_le_sub (hf (Nat.add_le_add_left hw b)) le_rfl).trans
      ((h.width hf hF).trans (le_mul_of_one_le_left hF.positive.le hu))
  obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hU.ne') hs
  have h₁ := (Nat.mul_le_mul_right w (mem_range.mp hj)).trans hw
  rw [Nat.succ_mul] at h₁
  exact ⟨_,Nat.le_add_right _ _,by omega,hj'⟩

def anchorWidth (τ : ℝ) (U : ℕ) := τ/(6*U)

theorem anchorWidth_pos (hτ : 0 < τ) (hU : 0 < U) : 0 < anchorWidth τ U :=
  div_pos hτ (by positivity)

theorem anchor_scale (h : Center a n b m τ) (hU : 0 < U) (hm : 6*U ≤ m) :
    anchorWidth τ U*n ≤ (m/(3*U):ℕ) := by
  let w := m/(3*U)
  have h₁ := Nat.lt_mul_div_succ m (by omega : 0 < 3*U)
  have h₂ : 0 < w := Nat.div_pos (by omega) (by omega)
  have h₃ : m ≤ 6*U*w := by
    change m < 3*U*(w+1) at h₁
    have hh := Nat.le_mul_of_pos_right U h₂
    rw [mul_add,mul_one,mul_assoc] at h₁
    rw [mul_assoc]
    omega
  have hn := (Nat.cast_pos (α:=ℝ)).mpr h.pos_n
  unfold anchorWidth
  rw [←h.ratio,div_mul_eq_mul_div,div_mul_cancel₀ _ hn.ne',
    div_le_iff₀ (by positivity : (0:ℝ)<6*U),mul_comm]
  exact_mod_cast h₃

theorem anchor_pair (h : Center a n b m τ) (hs : T.Sample a n H)
    (hF : Frame T.f a n σ) (hU : 0 < U) (hu : 1 ≤ U*σ) (hm : 6*U ≤ m)
    (he : 200*T.E a n ≤ anchorWidth τ U*discount l)
    (hh : Spread T.f a n (anchorWidth τ U) ρ) :
    ∃ i j, T.Pair a n l H i j ∧ b ≤ i ∧ i ≤ b+m ∧ b ≤ j ∧ j ≤ b+m ∧
      ρ*span T.f a n < T.f j-T.f i ∧ T.f j-T.f i ≤ σ*span T.f a n := by
  let w := m/(3*U)
  have hw : U*(3*w) ≤ m := by
    rw [←mul_assoc,mul_comm U]
    exact Nat.mul_div_le _ _
  obtain ⟨t,ht,ht',hm'⟩ := small_mesh h T.mono hF hU hu hw
  obtain ⟨hl,hr⟩ := h.inside
  have h₁ : Inside a n t w := ⟨by omega,by omega⟩
  have h₂ : Inside a n (t+2*w) w := ⟨by omega,by omega⟩
  have h₃ := anchor_scale h hU hm
  obtain ⟨i,hi,j,hj,hp⟩ := hs.pair (anchorWidth_pos h.pos_ratio hU) he h₁ h₃ h₂ h₃
  obtain ⟨hi,hi'⟩ := mem_bar.mp hi
  obtain ⟨hj,hj'⟩ := mem_bar.mp hj
  refine ⟨i,j,hp,by omega,by omega,by omega,by omega,?_,?_⟩
  · have h₄ : (i:ℝ)+w ≤ j := by exact_mod_cast (show i+w ≤ j by omega)
    exact hh i j (by omega) (by omega) (by omega)
      (h₃.trans (show (w:ℝ) ≤ (j:ℝ)-i by linarith only [h₄]))
  exact (sub_le_sub (T.mono (show j ≤ t+3*w by omega)) (T.mono hi)).trans hm'

end Coarse

end Directions.BandGap.Lift.Polar
