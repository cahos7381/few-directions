module

public import Directions.Reduction.BandGapPower

/-!
# Finite strip and energy estimates for a concentration of points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

variable {P S A Y : Finset ℂ} {x y u : ℂ} {δ R B q r g s w : ℝ} {a H L : ℕ}

theorem jamison_band_strip (hg : General P) (hS : S ⊆ P)
    (hx : x ∈ S) (hy : y ∈ S) (hu : ‖u‖ = 1)
    (ha : 0 < a) (hgap : 0 < g) (hs : 0 ≤ s) (hwidth : 2*w ≤ s*g)
    (hspan : (a:ℝ)*g < ‖y-x‖)
    (hslim : ∀ p ∈ S, ∀ q ∈ S, |det u p - det u q| ≤ w) :
    (1 - (a:ℝ)⁻¹) * S.card ≤ ((node (codes P) s (code u)).card : ℝ) + 1 :=
  BandGap.strip hg hS hx hy hu ha hgap hs hwidth hspan hslim

theorem jamison_band_budget (hg : General P) (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A)
    (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hH : 0 < H) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hsize : ((lines P).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) ^ L * A.card)
    (hsmall : 4 * δ ≤ q ^ H * R) :
    ∃ V E M, System P V E M (R/2) (2*q) (a:ℝ)⁻¹ ∧
      (∑ d ∈ V, M d) + Y.card ≤
        (2 + 12 * (a:ℝ)⁻¹) * (lines P).card + (Y.card : ℝ) * L / H :=
  BandGap.geometric hg hA hY hx hk hnear hfar hdiam ha hH hR hq hstep hB hsize hsmall

theorem jamison_band_variation (hg : General P) (hn : Isotropic P)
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
            remainder P (allowance P Y a H L) (R/2) q (a:ℝ)⁻¹ :=
  BandGap.estimate hg hn hA hY hx hk hnear hfar hdiam ha hH hR hq hstep hB hsize hsmall

theorem jamison_band_power (hg : General P) (hn : Isotropic P)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hthin : ∀ x ∈ P, (1 - (a:ℝ)⁻¹) * P.card ≤ (P.filter (fun y => R ≤ ‖y-x‖)).card)
    (hcut : (R/2)^2 ≤ (a:ℝ)⁻¹)
    (hm : 4 * ((lines P).card : ℝ) < (6 - 49 * (a:ℝ)⁻¹) * P.card)
    (z : ℂ) (hr : 0 ≤ r) :
    ((P.filter (fun y => ‖y-z‖ ≤ r)).card:ℝ) ≤
      max 1 (2 * (8 / (q^a * R))^((exponent a q)⁻¹) * P.card * r^((exponent a q)⁻¹)) :=
  BandGap.ball hg hn hdiam ha hR hq hstep hB hthin hcut hm z hr

end Directions
