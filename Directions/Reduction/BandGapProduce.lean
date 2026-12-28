module

public import Directions.Reduction.BandGapSystem

/-!
# A tight cluster gives a low-cost direction system
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {A Y : Finset ℂ} {δ R B : ℝ} {H L : ℕ} {radius : ℕ → ℝ}

/-- Joint direction and energy estimate from a small cluster
and a prescribed sequence of scales. -/
theorem produce (hg : General P) (hA : A ⊆ P) (hY : Y ⊆ P) (hx : x ∈ A)
    (hk : 2 ≤ A.card)
    (hnear : ∀ z ∈ A, ‖z-x‖ ≤ δ) (hfar : ∀ y ∈ Y, R ≤ ‖y-x‖)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B) (hR : δ < R)
    (ha : 2 ≤ a) (hgap : 0 < g) (hspan : (a:ℝ) * g < R)
    (hH : 0 < H) (hr : ∀ j, 0 < radius j) (hmono : Antitone radius)
    (hsize : ((lines P).card : ℝ) ≤ (1 + (a:ℝ)⁻¹) ^ L * A.card)
    (hres : 2*δ ≤ radius H * (R-δ))
    (hδ : ∀ j < H, 4 * δ ≤ radius j * g)
    (hB : ∀ j < H, 2 * a * (radius (j+1) * B) ≤ radius j * g) :
    ∃ V E M, System P V E M (a*g) (2 * radius 1) (a:ℝ)⁻¹ ∧
      (∑ d ∈ V, M d) + Y.card ≤
        (2 + 12 * (a:ℝ)⁻¹) * (lines P).card + (Y.card : ℝ) * L / H := by
  have hb₀ : 0 ≤ B := le_trans (norm_nonneg _) (hdiam x (hA hx) x (hA hx))
  have hw (j : ℕ) (hj : j < H) : 4 * (radius (j+1) * B) ≤ radius j * g := by
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (4:ℝ) ≤ 2*a)
      (mul_nonneg (hr _).le hb₀)) (hB j hj)
  obtain ⟨j,hj,T,ht,hsep,hcost,_⟩ := local_budget hg hA hY hx hk hnear hfar
    (fun y hy => hdiam y (hY hy) x (hA hx)) hR ha hgap hspan hH (fun j => (hr j).le)
      hmono hsize hres hδ hw
  have hsys := bucket_system hg ht hsep ha (hr _).le (hr _) hgap hdiam (hB j hj)
  rw [← sum_weight ht hsep (hr _).le] at hcost
  refine ⟨_,_,_,⟨hsys.labels,hsys.disjoint,hsys.cover,?_,hsys.nonneg,hsys.bound⟩,hcost⟩
  intro d hd e he
  exact le_trans (hsys.angle d hd e he)
    (mul_le_mul_of_nonneg_left (hmono (show 1 ≤ j+1 by omega)) (by norm_num))

end BandGap

end Directions
