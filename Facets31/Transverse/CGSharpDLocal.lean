/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDPotential

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! The same supporting line applies to all nonempty lattice classes. -/

open Real

variable {d : ℕ} {m e θ W t β : ℝ} {Z : Finset ℂ} {h : ℂ → ℝ}

theorem local_support (hd : 1≤d) (hex : Expansion d m e)
    (hθ : 0<θ) (hp : (d:ℝ)*θ+log (d.factorial:ℝ) ≤ (d:ℝ)*log W)
    (ht : 0<t) (hW : t≤W) (hz : 2*gap W t≤θ) :
    m*((d:ℝ)*(1+θ)) ≤ slope W θ t*(m*log m)+e*value W θ t := by
  have hs := slope_nonneg hθ ht hW
  have hm := zero_lt_one.trans_le hex.one
  have hu := mul_le_mul_of_nonneg_left (slope_lower hθ ht hW hz)
    (Nat.cast_nonneg (α:=ℝ) d)
  have hv : (d:ℝ)*(1+θ) ≤ slope W θ t*((d:ℝ)*(1+log t)-log (d.factorial:ℝ)) := by
    unfold gap at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hp hs]
  have hw := mul_le_mul_of_nonneg_left (hex.support hd ht) hs
  linarith only [mul_le_mul_of_nonneg_left hv hm.le,hw,
    mul_le_mul_of_nonneg_left (cost_lower hθ ht hW) hex.pos.le]

theorem local_class (hd : 1≤d) (hex : Expansion d Z.card e)
    (hθ : 0<θ) (hp : (d:ℝ)*θ+log (d.factorial:ℝ) ≤ (d:ℝ)*log W)
    (ht : 0<t) (hW : t≤W) (hz : 2*gap W t≤θ)
    (hh : ∀ x∈Z, 0<h x ∧ h x≤W)
    (he : (∑ x∈Z,h x)+(Z.card:ℝ)*log Z.card ≤ (Z.card:ℝ)*t) :
    ∑ x∈Z, (value W θ (h x)+(d:ℝ)*(1+θ)) ≤
      ((Z.card:ℝ)+e)*value W θ t := by
  have hu := local_support hd hex hθ hp ht hW hz
  have hs := sum_le_sum (s:=Z) fun x hx =>
    tangent hθ (hh x hx).1 (hh x hx).2 ht hW
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,
    sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [hs,hu,mul_le_mul_of_nonneg_left he (slope_nonneg hθ ht hW)]

theorem shifted {δ : ℝ} (hθ : 0<θ) (ht : 0<t) (hδ : 0≤δ) (hW : t+δ≤W)
    (hz : 2*gap W t≤θ) : value W θ (t+δ) ≤ value W θ t+2*δ := by
  have he : t≤t+δ := by linarith
  have hu := (slope_secant hθ ht he hW).2
  linarith only [hu,mul_le_mul_of_nonneg_right (slope_upper hθ ht (he.trans hW) hz) hδ]

end Directions.Critical.ComplexGap.SharpD
