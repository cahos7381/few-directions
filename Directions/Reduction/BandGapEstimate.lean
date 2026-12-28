module

public import Directions.Reduction.BandGapVariation

/-!
# A finite energy bound and its first variation from one tight cluster
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε : ℝ} {U : ℂ → ℂ} {d : ℂ}

variable {a H L : ℕ} {A Y : Finset ℂ} {δ R B : ℝ} {x : ℂ}

def allowance (P Y : Finset ℂ) (a H L : ℕ) : ℝ :=
  (2 + 12 * (a:ℝ)⁻¹) * (lines P).card + (Y.card : ℝ) * L / H - Y.card

def remainder (P : Finset ℂ) (b t q ε : ℝ) :=
  2 * b * P.card - (1-ε) * ((1-q^2) * ((4-t^2) * (P.card : ℝ)^2))

theorem error_le {b : ℝ} (hb : ∑ d ∈ V, M d ≤ b) :
    deficit P V M t q ε ≤ remainder P b t q ε := by
  unfold deficit remainder
  exact sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb zero_le_two) (Nat.cast_nonneg _)) le_rfl

theorem scalar (hn : Isotropic P) (hp : P.Nonempty) (h : System P V E M t (2*q) ε)
    (ht : 0 ≤ t) (hq : q^2 ≤ 1) (he : ε ≤ 1)
    {b : ℝ} (hb : ∑ d ∈ V, M d ≤ b) :
    (1-ε) * (1-q^2) * (4-t^2) * P.card ≤ 2 * b := by
  have hd := (deficit_nonneg hn h ht hq he).trans (error_le hb)
  unfold remainder at hd
  have hp' : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  apply le_of_mul_le_mul_right _ hp'
  linarith

theorem variation_allowance (hn : Isotropic P) (h : System P V E M t (2*q) ε)
    (ht : 0 ≤ t) (hq : q^2 ≤ 1) (he : ε ≤ 1)
    {b : ℝ} (hb : ∑ d ∈ V, M d ≤ b) (hu : Supports V U)
    (Z : ℂ → ℂ → ℝ) (hz : ∀ d ∈ V, ∀ p ∈ P, |Z d p| ≤ 1) :
    (first P V E M ε (base U) Z)^2 ≤
      2 * b * P.card * remainder P b t q ε := by
  have h₁ : 0 ≤ ∑ d ∈ V, M d := sum_nonneg h.nonneg
  have h₂ := h₁.trans hb
  exact (first_bound hn h hu ht hq he Z hz).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two)
      (Nat.cast_nonneg _)) (error_le hb) (deficit_nonneg hn h ht hq he) (by positivity))

theorem estimate (hg : General P) (hn : Isotropic P)
    (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A) (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hH : 0 < H) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hsize : ((lines P).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) ^ L * A.card)
    (hsmall : 4 * δ ≤ q ^ H * R) :
    (1-(a:ℝ)⁻¹) * (1-q^2) * (4-(R/2)^2) * P.card ≤ 2 * allowance P Y a H L ∧
    ∃ V E M, System P V E M (R/2) (2*q) (a:ℝ)⁻¹ ∧
      (∑ d ∈ V, M d) ≤ allowance P Y a H L ∧
      ∀ U, Supports V U → ∀ Z, (∀ d ∈ V, ∀ p ∈ P, |Z d p| ≤ 1) →
        (first P V E M (a:ℝ)⁻¹ (base U) Z)^2 ≤
          2 * allowance P Y a H L * P.card *
            remainder P (allowance P Y a H L) (R/2) q (a:ℝ)⁻¹ := by
  obtain ⟨J,F,m,hs,hc⟩ := geometric hg hA hY hx hk hnear hfar hdiam ha hH hR hq
    hstep hB hsize hsmall
  have hb : (∑ d ∈ J, m d) ≤ allowance P Y a H L := le_sub_iff_add_le.mpr hc
  have ha₂ : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hq' : q ≤ 1 := by linarith [mul_le_mul_of_nonneg_right ha₂ hq.le]
  have hq₂ : q ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hq.le zero_le_one).mpr hq'
  have hi : (a:ℝ)⁻¹ ≤ 1 := by linarith [(inverse_bounds ha).2]
  have ht : 0 ≤ R / 2 := by positivity
  exact ⟨scalar hn ⟨x,hA hx⟩ hs ht hq₂ hi hb,J,F,m,hs,hb,
    fun _ hu Z hz => variation_allowance hn hs ht hq₂ hi hb hu Z hz⟩

end BandGap

end Directions
