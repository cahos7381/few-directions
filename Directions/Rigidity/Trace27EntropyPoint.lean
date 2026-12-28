module

public import Directions.Rigidity.Trace27EntropyNull

/-!
# A signed mixed derivative as the pointwise limit of normalized Euler differences
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

def signedMix (u : ℂ → ℝ) (z : ℂ) := polarity (dx u z) (dy u z) * dy (dx u) z

theorem local_diff_bound (u : ℂ → ℝ) (z : ℂ) (h : ℝ) :
    |localDiff u z h / h^2| ≤ 9*|corner u z 1 I h/h^2| := by
  rw [abs_div,abs_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [corner,one_mul]
  exact grid_bound (u z) (u (z+h)) (u (z+I*h)) (u (z+h+I*h))

theorem local_diff_identity (hu : ContDiff ℝ 2 u) (hx : dx u z ≠ 0) (hy : dy u z ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      localDiff u z h = polarity (dx u z) (dy u z) * corner u z 1 I h := by
  filter_upwards [move_aligned hu z 1 0,move_aligned hu z I 0,
    move_aligned hu z I 1,move_aligned hu z 1 I] with h ha hb hc hd
  simp only [one_mul,zero_mul,add_zero,add_right_comm z (I*h) (h:ℂ)] at ha hb hc hd
  rw [corner,one_mul]
  exact grid_aligned hx hy ha hb hc hd

theorem local_diff_limit (hu : ContDiff ℝ 2 u)
    (hz : dx u z * dy u z = 0 → dy (dx u) z = 0) :
    Tendsto (fun h => localDiff u z h / h^2) (𝓝[>] (0:ℝ)) (𝓝 (signedMix u z)) := by
  have ht : Tendsto (fun h => corner u z 1 I h / h^2) (𝓝[>] (0:ℝ)) (𝓝 (dy (dx u) z)) :=
    corner_limit hu z 1 I
  by_cases he : dx u z * dy u z = 0
  · rw [hz he] at ht
    rw [signedMix,hz he,mul_zero]
    have hb := ht.abs.const_mul 9
    rw [abs_zero,mul_zero] at hb
    exact squeeze_zero_norm (fun h => by rw [Real.norm_eq_abs]; exact local_diff_bound u z h) hb
  have hp := (mul_ne_zero_iff.mp he)
  apply (ht.const_mul (polarity (dx u z) (dy u z))).congr'
  filter_upwards [local_diff_identity hu hp.1 hp.2] with h hh
  rw [hh,mul_div_assoc]

theorem local_diff_limit_ae (hu : ContDiff ℝ 2 u) :
    ∀ᵐ z, Tendsto (fun h => localDiff u z h / h^2) (𝓝[>] (0:ℝ)) (𝓝 (signedMix u z)) :=
  (zero_mixed_ae hu).mono fun _ => local_diff_limit hu

end Wolff
end Directions
