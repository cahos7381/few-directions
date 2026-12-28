module

public import Directions.Rigidity.Mantle27SoftProfile
public import Directions.Rigidity.BandGapVariableKernel
public import Directions.Rigidity.Trace27EntropyBasic

/-!
# The source-wise quartic regularization and its scalar profile
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.BandGap


open Real Metric
open scoped ComplexConjugate
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {r t : ℝ} {z w a : ℂ} {K : Set ℂ} {σ : ℂ → ℝ}

def softLog (r : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ ≤ r then log r - 3/4 + ‖z‖^2/r^2 - ‖z‖^4/(4*r^4) else log ‖z‖

def softLap (r : ℝ) (z : ℂ) : ℝ := 4/r^2 * max (1 - ‖z‖^2/r^2) 0

def softPotential (ν : Measure ℂ) (σ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ y, softLog (σ y) (z-y) ∂ν

namespace Radial

theorem square_le (hr : 0 < r) (z : ℂ) : ‖z‖^2/r^2 ≤ 1 ↔ ‖z‖ ≤ r := by
  rw [div_le_iff₀ (by positivity),one_mul,sq_le_sq₀ (norm_nonneg _) hr.le]

theorem soft_eq (hr : 0 < r) (z : ℂ) :
    softLog r z = log r + profile (‖z‖^2/r^2) := by
  simp only [softLog,profile,square_le hr]
  by_cases h : ‖z‖ ≤ r
  · rw [ite_eq_left h,ite_eq_left h]
    ring
  rw [ite_eq_right h,ite_eq_right h,log_div (pow_ne_zero 2 (hr.trans (lt_of_not_ge h)).ne')
    (pow_ne_zero 2 hr.ne'),log_pow,log_pow]
  push_cast
  ring

def family (z : ℂ) (p : ℂ × ℝ) := softLog p.2 (z-p.1)

def domain : Set (ℂ × ℝ) := univ ×ˢ Ioi 0

theorem family_smooth :
    ContDiffOn ℝ 2 (Function.uncurry family) (univ ×ˢ domain) := by
  have hp (p : ℂ × ℂ × ℝ) (h : p ∈ univ ×ˢ domain) : 0 < p.2.2 := h.2.2
  have hs : ContDiff ℝ 2 (fun p : ℂ × ℂ × ℝ => p.2.2) := by fun_prop
  have hd : ContDiff ℝ 2 (fun p : ℂ × ℂ × ℝ => p.1-p.2.1) := by fun_prop
  have hq : ContDiff ℝ 2 (fun p : ℂ × ℂ × ℝ => ‖p.1-p.2.1‖^2) := by
    simp_rw [Complex.sq_norm,Complex.normSq_apply]
    have hx := Complex.reCLM.contDiff.comp hd
    have hy := Complex.imCLM.contDiff.comp hd
    exact (hx.mul hx).add (hy.mul hy)
  refine (((hs.contDiffOn).log (fun p h => (hp p h).ne')).add
    (profile_smooth.comp_contDiffOn ((hq.contDiffOn).div
      (hs.pow 2).contDiffOn (fun p h => pow_ne_zero 2 (hp p h).ne')))).congr ?_
  exact fun p h => soft_eq (hp p h) _

end Radial

end Directions.BandGap
