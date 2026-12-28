module

public import Directions.Reduction.BandGapProduce

/-!
# Geometric scales and the small-cluster energy obstruction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {A Y : Finset ℂ} {δ R B q : ℝ} {H L : ℕ}

/-- A cluster of radius at most R*q^H/4 forces the entire long-edge graph
to have a near-parallel grouping with explicit common slack and cost. -/
theorem geometric (hg : General P) (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A)
    (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (ha : 2 ≤ a) (hH : 0 < H) (hR : 0 < R) (hq : 0 < q)
    (hstep : 2 * a * q ≤ 1) (hB : 4 * a * a * (q * B) ≤ R)
    (hsize : ((lines P).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) ^ L * A.card)
    (hsmall : 4 * δ ≤ q ^ H * R) :
    ∃ V E M, System P V E M (R/2) (2*q) (a:ℝ)⁻¹ ∧
      (∑ d ∈ V, M d) + Y.card ≤
        (2 + 12 * (a:ℝ)⁻¹) * (lines P).card + (Y.card : ℝ) * L / H := by
  have ha₂ : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith
  have hq' : q ≤ 1 := by linarith [mul_le_mul_of_nonneg_right ha₂ hq.le]
  have hm : Antitone (fun j : ℕ => q^j) :=
    fun _ _ hj => pow_le_pow_of_le_one hq.le hq' hj
  have hle : q ^ H ≤ 1 := pow_le_one₀ hq.le hq'
  have hδ : δ < R/2 := by linarith [mul_le_mul_of_nonneg_right hle hR.le]
  let g := R / (2 * a)
  have hgap : 0 < g := by unfold g; positivity
  have hid : (a:ℝ)*g = R/2 := by unfold g; field_simp
  have hres : 2 * δ ≤ q ^ H * (R-δ) := by
    linarith [mul_le_mul_of_nonneg_left hδ.le (show 0 ≤ q^H by positivity)]
  have hs (j) (hj : j < H) : 4 * δ ≤ q ^ j * g := by
    have hw : q * R ≤ g := by
      unfold g
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*a)]
      linarith [mul_le_mul_of_nonneg_right hstep hR.le]
    calc
      _ ≤ q ^ H * R := hsmall
      _ ≤ q ^ (j+1) * R := mul_le_mul_of_nonneg_right (hm (Nat.succ_le_of_lt hj)) hR.le
      _ ≤ q ^ j * g := by
        rw [pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hb (j : ℕ) (_hj : j < H) : 2 * a * (q^(j+1) * B) ≤ q ^ j * g := by
    have hw : 2 * a * (q*B) ≤ g := by
      unfold g
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*a)]
      linarith
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ q^j by positivity)]
  have h := produce hg hA hY hx hk hnear hfar hdiam
    (show δ < R by linarith) ha hgap (show (a:ℝ)*g < R by linarith) hH
    (radius:=fun j => q ^ j) (fun _ => by positivity) hm hsize hres hs hb
  simpa only [hid,pow_one] using h

end BandGap

end Directions
