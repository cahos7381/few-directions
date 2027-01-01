/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseMotion

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Calibration on the intervals to either side of the center
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


structure Interior (G : ℝ → ℝ) (A B X Y τ : ℝ) : Prop where
  mono : Monotone G
  left : A ≤ X
  mid : X ≤ Y
  right : Y ≤ B
  range : inc G X Y ≤ 2*τ
  front : 1/8 ≤ inc G A X
  back : 1/8 ≤ inc G Y B
  pos : 0 < τ
  small : τ ≤ 1

theorem calibrate {L U : ℝ} (hl : 1/8 ≤ L) (hu : U ≤ L+2*τ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hτ : 0 < τ) (he : e ≤ τ)
    (h : q*L ≤ p*U+e) : q-p ≤ 24*τ := by
  by_cases hq : q ≤ p
  · linarith only [hq,hτ]
  have h₁ := mul_le_mul_of_nonneg_left hu hp
  have h₂ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (le_of_not_ge hq))
  have h₃ := mul_le_of_le_one_left hτ.le hp'
  linarith only [h₁,h₂,h₃,h,he]

theorem Motion.calibrated (hm : Motion G A B h p q e) (hi : Interior G A B X Y τ)
    (hh : 0 ≤ h) (hy : X+h ≤ Y) (he : e ≤ τ) :
    |p-q| ≤ 24*τ := by
  have hx := hi.left
  have hb := hi.right
  have h₁ : inc G (A+h) (X+h) ≤ inc G A X+2*τ := by
    have h₃ := hi.range
    unfold inc at *
    linarith only [h₃,hi.mono hy,hi.mono (by linarith : A ≤ A+h)]
  have h₂ : inc G X (B-h) ≤ inc G (X+h) B+2*τ := by
    have h₃ := hi.range
    unfold inc at *
    linarith only [h₃,hi.mono hy,hi.mono (by linarith : B-h ≤ B)]
  have hleft := hm.moves A X le_rfl hx (hy.trans hb)
  have hright := hm.moves X (B-h) hx (by linarith) (by linarith)
  rw [sub_add_cancel] at hright
  have h₃ : 1/8 ≤ inc G (X+h) B :=
    hi.back.trans (sub_le_sub le_rfl (hi.mono hy))
  exact abs_sub_le_iff.mpr
    ⟨calibrate hi.front h₁ hm.snd.1 hm.snd.2 hi.pos he
      (by linarith only [(abs_le.mp hleft).2]),
    calibrate h₃ h₂ hm.fst.1 hm.fst.2 hi.pos he
      (by linarith only [(abs_le.mp hright).1])⟩

theorem Interior.sub (hi : Interior G A B X Y τ) (hx : X ≤ x) (hy : y ≤ Y) :
    inc G x y ≤ 2*τ :=
  (sub_le_sub (hi.mono hy) (hi.mono hx)).trans hi.range

theorem Motion.nearly_equal (hm : Motion G A B h p q e) (hi : Interior G A B X Y τ)
    (hh : 0 ≤ h) (hx : X ≤ x) (hxy : x ≤ y) (hy : y+h ≤ Y) (he : e ≤ τ^2) :
    |inc G x y-inc G (x+h) (y+h)| ≤ 49*τ^2 := by
  have hτ := hi.pos
  have hτ' : τ^2 ≤ τ := by rw [pow_two];exact mul_le_of_le_one_left hτ.le hi.small
  have h₁ := hm.calibrated hi hh (by linarith) (he.trans hτ')
  have h₂ := hm.moves x y (hi.left.trans hx) hxy (hy.trans hi.right)
  have h₃ : |inc G x y| ≤ 2*τ := by
    rw [inc,abs_of_nonneg (sub_nonneg.mpr (hi.mono hxy))]
    exact hi.sub hx (by linarith)
  have h₄ : |inc G (x+h) (y+h)| ≤ 2*τ := by
    rw [inc,abs_of_nonneg (sub_nonneg.mpr (hi.mono (show x+h ≤ y+h by linarith)))]
    exact hi.sub (by linarith) hy
  have h₅ := mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity)
  have h₆ := mul_le_mul h₁ h₄ (abs_nonneg _) (by positivity)
  rw [←abs_mul,abs_le] at h₅ h₆
  rw [abs_le] at h₂ ⊢
  rcases hm.normalized with rfl|rfl
  · constructor <;> linarith only [he,h₆.1,h₆.2,h₂.1,h₂.2]
  constructor <;> linarith only [he,h₅.1,h₅.2,h₂.1,h₂.2]

theorem round_steps (hd : 0 ≤ d) (ht : d < Q*h) :
    ∃ j : ℕ, j ≤ Q ∧ j*h ≤ d ∧ d < j*h+h := by
  have H : ∃ i : ℕ, d < i*h := ⟨Q,ht⟩
  have hi := Nat.find_spec H
  have hj := Nat.find_min' H ht
  have hp : 0 < Nat.find H := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_mul] at hi
    exact hd.not_gt hi
  obtain ⟨j,hj'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hh := le_of_not_gt (Nat.find_min H (show j < Nat.find H by omega))
  rw [hj',Nat.cast_succ,add_mul,one_mul] at hi
  exact ⟨j,by omega,hh,hi⟩

def Modulus (G : ℝ → ℝ) (w ε : ℝ) :=
  ∀ x y : ℝ, x ≤ y → y-x ≤ w → inc G x y ≤ ε

theorem Motion.second (hm : Motion G A B h p q e) (hi : Interior G A B X Y τ)
    (hh : 0 < h) (hQ : Y-X < Q*h) (he : 0 ≤ e) (hq : Q*e ≤ τ^2)
    (hc : Modulus G h (τ^2/2))
    (s d : ℝ) (hd : 0 ≤ d) (hl : X ≤ s-d) (hr : s+d ≤ Y) :
    |G (s-d)-2*G s+G (s+d)| ≤ 50*τ^2 := by
  obtain ⟨j,hj,hlo,hhi⟩ := round_steps hd (show d < Q*h by linarith)
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) he
  have h₂ := (hm.power hh.le j).nearly_equal hi
    (by positivity) hl (show s-d ≤ s by linarith) (by linarith) (h₁.trans hq)
  have h₃ := hc (s-d+j*h) s (by linarith) (by linarith)
  have h₄ := hc (s+j*h) (s+d) (by linarith) (by linarith)
  have h₅ := hi.mono (show s-d+j*h ≤ s by linarith)
  have h₆ := hi.mono (show s+j*h ≤ s+d by linarith)
  unfold inc at h₂ h₃ h₄
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith only [h₂.1,h₂.2,h₃,h₄,h₅,h₆,sq_nonneg τ]

end Coarse

end Directions.BandGap.Lift.Polar
