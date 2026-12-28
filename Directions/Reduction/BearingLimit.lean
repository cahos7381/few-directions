module

public import Directions.Reduction.BearingKernel
public import Directions.Reduction.BandGapArcLimit
public import Directions.Reduction.JamisonBandGapAngular

/-!
# Joint limits of the normalized directional product
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}

open BandGap

variable {Λ : Measure ℂ} {Q : ℕ → Finset ℂ} {t : ℕ → ℂ}

theorem fixed_limit (h : ArcLimit Q Λ) (hv : v.im≠0) :
    Tendsto (fun i => Frost.average (Q i).card (codes (Q i)) (kernel v))
      atTop (𝓝 (potential Λ v)) := by
  obtain ⟨f,hf,he⟩ := kernel_test hv
  have hh : f =ᵐ[Λ] kernel v := h.unit.mono fun _ hd => he _ hd
  unfold potential
  rw [←integral_congr_ae hh]
  apply (h.weak _ hf).congr
  intro i
  unfold Frost.average
  rw [sum_congr rfl (fun x (hx : x∈codes (Q i)) => he _ (norm_direction hx))]

theorem per_direction_bound {f g : ℂ → ℝ} {ε : ℝ}
    (hh : ∀ x, ‖x‖=1 → |f x - g x| ≤ ε) (P : Finset ℂ) :
    |Frost.average P.card (codes P) f - Frost.average P.card (codes P) g| ≤
      directionRatio P * ε := by
  unfold Frost.average directionRatio
  rw [←sub_div,←sum_sub_distrib,abs_div,show |(P.card:ℝ)|=(P.card:ℝ) by simp,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_sum fun x hx => hh x (norm_direction hx))
  simp

theorem factor_limit (h : ArcLimit Q Λ) (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Tendsto (fun i => Real.log ‖factor (Q i) (t i)‖ / ((Q i).card:ℝ))
      atTop (𝓝 (potential Λ v)) := by
  obtain ⟨T,-,-,hn,ht'⟩ := local_parameter ht hv
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hm := h.eventual
  filter_upwards [Metric.tendsto_nhds.mp (fixed_limit h hv) (ε/2) (by positivity),
    hm,ht',kernel_moves ht hv (show 0<ε/4 by positivity)] with i hi hb hy hx
  have hd := per_direction_bound (f:=kernel (t i)) (g:=kernel v)
    (fun d h => (hx d h).le) (Q i)
  have hw := hd.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [log_factor (hn _ hy),Real.dist_eq,abs_lt]
  rw [Real.dist_eq,abs_lt] at hi
  constructor <;> linarith only [hi,abs_le.mp hw]

end Bearing

end Directions
