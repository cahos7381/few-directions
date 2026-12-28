module

public import Directions.Reduction.BandGapEstimate

/-!
# A fixed direction deficit rules out an arbitrarily deep cluster
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P A Y : Finset ℂ} {x : ℂ} {δ R B q : ℝ} {a H L : ℕ}

theorem threshold {ε n m y t q : ℝ} (hn : 0 ≤ n) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hy : (1 - ε)*n ≤ y) (hm : m ≤ 3/2*n) (ht : t^2 ≤ ε) (hq : q^2 ≤ ε)
    (hs : (1-ε) * (1-q^2) * (4-t^2) * n ≤ 2 * ((2 + 12*ε)*m + y*ε - y)) :
    (6 - 49*ε)*n ≤ 4*m := by
  have h₁ : (1-ε) * (1-q^2) ≤ 1 := by
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg q))
      (sub_nonneg.mpr he')) (by linarith)
  have h₂ : 1 - 2*ε ≤ (1-ε) * (1-q^2) := by
    linarith [mul_nonneg he (sq_nonneg q)]
  have h₃ : 4 - 9*ε ≤ (1-ε) * (1-q^2) * (4-t^2) := by
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]
  have h₄ := mul_le_mul_of_nonneg_right h₃ hn
  have h₅ := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr he')
  have h₆ := mul_le_mul_of_nonneg_left hm he
  linarith [mul_nonneg (sq_nonneg ε) hn]

theorem tiny_step (ha : 2 ≤ a) (hq : 0 < q) (hs : 2 * a * q ≤ 1) :
    q < 1 ∧ q^2 ≤ (a:ℝ)⁻¹ := by
  have ha₂ : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith
  have hq' : q < 1 := by linarith [mul_le_mul_of_nonneg_right ha₂ hq.le]
  have he : q ≤ (a:ℝ)⁻¹ := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_inv_cancel₀ hp.ne']
    linarith
  exact ⟨hq',by linarith [mul_le_mul_of_nonneg_left hq'.le hq.le]⟩

/-- A strict fixed deficit excludes the entire geometric progression
of bad scales down to q^(a*L). -/
theorem margin (hg : General P) (hn : Isotropic P)
    (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A) (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hL : 0 < L) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hsize : ((lines P).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) ^ L * A.card)
    (hthin : (1 - (a:ℝ)⁻¹) * P.card ≤ Y.card)
    (hcut : (R/2)^2 ≤ (a:ℝ)⁻¹)
    (hm : 4 * ((lines P).card : ℝ) < (6 - 49 * (a:ℝ)⁻¹) * P.card) :
    q ^ (a*L) * R < 4 * δ := by
  by_contra! hs
  have ha' : 0 < a := by omega
  have hH := Nat.mul_pos ha' hL
  have hd := (estimate hg hn hA hY hx hk hnear hfar hdiam ha hH hR hq
    hstep hB hsize hs).1
  obtain ⟨hi,hii⟩ := inverse_bounds ha
  have ht : (Y.card:ℝ) * L / (↑(a*L) : ℝ) = Y.card * (a:ℝ)⁻¹ := by
    rw [Nat.cast_mul]
    field_simp
  rw [allowance,ht] at hd
  have hm' : ((lines P).card : ℝ) ≤ 3/2 * P.card := by
    linarith [mul_nonneg hi.le (Nat.cast_nonneg (α:=ℝ) P.card)]
  exact (not_le_of_gt hm) (threshold (by positivity) hi.le (by linarith) hthin hm'
    hcut (tiny_step ha hq hstep).2 hd)

end BandGap

end Directions
