module

public import Directions.Reduction.BandGapExponent

/-!
# Power-law anti-concentration in every disk at a fixed direction deficit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P A Y : Finset ℂ} {x : ℂ} {δ R B q r : ℝ} {a : ℕ}

/-- The bound is uniform in the size of the cluster, including two-point clusters. -/
theorem spread (hg : General P) (hn : Isotropic P)
    (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A) (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hthin : (1 - (a:ℝ)⁻¹) * P.card ≤ Y.card)
    (hcut : (R/2)^2 ≤ (a:ℝ)⁻¹)
    (hm : 4 * ((lines P).card : ℝ) < (6 - 49 * (a:ℝ)⁻¹) * P.card) :
    (A.card:ℝ) < 2 * P.card * (4 * δ / (q^a * R))^((exponent a q)⁻¹) := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hA hx⟩)
  have hk' : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hkn : (A.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hA)
  have hm' : ((lines P).card:ℝ) ≤ 2 * P.card := by
    linarith [mul_nonneg (inverse_bounds ha).1.le hn'.le]
  have hq' := (tiny_step ha hq hstep).1
  have hp := exponent_pos ha hq hq'
  have hsmall := margin hg hn hA hY hx hk hnear hfar hdiam ha (depth_pos ha hk' hkn)
    hR hq hstep hB (hm'.trans (depth_size ha hk' hkn)) hthin hcut hm
  have hrad := mul_le_mul_of_nonneg_right (radius_factor ha hk' hkn hq hq') hR.le
  have ht : 0 < (A.card : ℝ) / (2 * P.card) := by positivity
  have ht' : ((A.card : ℝ) / (2 * P.card))^(exponent a q) < 4 * δ / (q^a * R) := by
    rw [lt_div_iff₀ (by positivity : 0 < q^a * R)]
    linarith
  have hfin := Real.rpow_lt_rpow (Real.rpow_nonneg ht.le _) ht' (inv_pos.mpr hp)
  rw [← Real.rpow_mul ht.le, mul_inv_cancel₀ hp.ne',Real.rpow_one] at hfin
  rw [mul_comm (2 * (P.card:ℝ)),← div_lt_iff₀ (by positivity : 0 < 2 * (P.card:ℝ))]
  exact hfin

/-- One coarse-scale anti-concentration estimate plus a direction deficit
implies a power law for every disk. -/
theorem ball (hg : General P) (hn : Isotropic P)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hthin : ∀ x ∈ P, (1 - (a:ℝ)⁻¹) * P.card ≤ (P.filter (fun y => R ≤ ‖y-x‖)).card)
    (hcut : (R/2)^2 ≤ (a:ℝ)⁻¹)
    (hm : 4 * ((lines P).card : ℝ) < (6 - 49 * (a:ℝ)⁻¹) * P.card)
    (z : ℂ) (hr : 0 ≤ r) :
    ((P.filter (fun y => ‖y-z‖ ≤ r)).card:ℝ) ≤
      max 1 (2 * (8 / (q^a * R))^((exponent a q)⁻¹) * P.card * r^((exponent a q)⁻¹)) := by
  let A := P.filter fun y => ‖y-z‖ ≤ r
  have hA : A ⊆ P := filter_subset _ _
  by_cases hk : 2 ≤ A.card
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    have hnear (y) (hy : y ∈ A) : ‖y-x‖ ≤ 2*r := by
      have htri := dist_triangle y z x
      rw [dist_comm z x,dist_eq_norm,dist_eq_norm,dist_eq_norm] at htri
      linarith [(mem_filter.mp hy).2,(mem_filter.mp hx).2]
    have hh := spread hg hn hA (filter_subset (fun y => R ≤ ‖y-x‖) P) hx hk hnear
      (fun _ h => (mem_filter.mp h).2) hdiam ha hR hq hstep hB (hthin x (hA hx)) hcut hm
    rw [show 4*(2*r)/(q^a*R)=(8/(q^a*R))*r by ring,
      Real.mul_rpow (by positivity : 0 ≤ 8 / (q^a*R)) hr] at hh
    exact le_max_of_le_right (hh.le.trans (le_of_eq (by ring)))
  · have h : (A.card:ℝ) ≤ 1 := by exact_mod_cast (show A.card ≤ 1 by omega)
    exact le_max_of_le_left h

end BandGap

end Directions
