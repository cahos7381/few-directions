module

public import Directions.Margin.Sift27Nearby

/-!
# Moving a direction between the inner and outer code balls
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}
variable {E F : Finset (ℂ × ℂ)}
variable {w u v : ℂ} {Q : Finset Five}
open Wiring.Sectors

theorem label_shift (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hd : d ∈ T) (hx : x ∈ P) (hy : y ∈ P) (hu : u ≠ 0)
    (hc : code u ∈ innerBall (codes P) t d)
    (hm : 4*q*‖y-x-u‖ ≤ t d * ‖u‖) :
    y ≠ x ∧ code (y-x) ∈ outerBall (codes P) q t d := by
  have hp := g.positive
  have ht := h.pos d hd
  have hj := h.small d hd
  have hv := norm_pos_iff.mpr hu
  have hne : y ≠ x := by
    intro heq
    rw [heq,sub_self,zero_sub,norm_neg] at hm
    linarith [mul_le_mul_of_nonneg_right hj hv.le,mul_pos hp hv]
  have h₁ : dist (code u) (code (y-x)) ≤ t d / q / 2 := by
    rw [dist_comm]
    have hm' : 2 * ‖u-(y-x)‖ ≤ t d / q / 2 * ‖u-0‖ := by
      rw [norm_sub_rev u,sub_zero]
      field_simp
      linarith
    simpa only [sub_zero] using label_of_short_move (sub_ne_zero.mpr hne) hu hm'
  have h₂ : t d ≤ t d/q/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left g.qle ht.le]
  refine ⟨hne,mem_node.mpr ⟨code_sub_mem hy hx hne,?_⟩⟩
  exact (dist_triangle d (code u) (code (y-x))).trans
    (by linarith [(mem_node.mp hc).2])

theorem shift_long (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hd : d ∈ T) (hx : x ∈ P) (hy : y ∈ P)
    (hu : R/2 < ‖v-u‖) (hc : code (v-u) ∈ innerBall (codes P) t d)
    (hm : ‖y-v‖ + ‖x-u‖ ≤ 4*t d) :
    y ≠ x ∧ code (y-x) ∈ outerBall (codes P) q t d := by
  have h₀ : 0 < ‖v-u‖ := by linarith [g.radius]
  have hshift : ‖y-x-(v-u)‖ ≤ 4*t d := by
    rw [show y-x-(v-u) = y-v-(x-u) by ring]
    exact (norm_sub_le _ _).trans hm
  apply label_shift g h hd hx hy (norm_pos_iff.mp h₀) hc
  have hq := g.positive
  linarith [mul_le_mul_of_nonneg_left hshift hq.le,
    mul_le_mul_of_nonneg_left g.tiny (h.pos _ hd).le,
    mul_le_mul_of_nonneg_left hu.le (h.pos _ hd).le,
    mul_pos hq (h.pos _ hd)]

end Directions.BandGap.Sift
