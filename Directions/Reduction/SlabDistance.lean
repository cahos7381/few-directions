module

public import Directions.Reduction.SlabIntegral

/-!
# Distance energy of finite measures on a bounded real interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}

def mass (μ : Measure ℝ) : ℝ := μ.real Set.univ

def first (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

def value (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, |x - y| ∂μ

def energy (μ ν : Measure ℝ) : ℝ := ∫ x, value ν x ∂μ

def Within (μ : Measure ℝ) (a b : ℝ) : Prop := ∀ᵐ x ∂μ, a ≤ x ∧ x ≤ b

def Bounded (μ : Measure ℝ) : Prop := Within μ (-3 / 2) (3 / 2)

theorem mass_pos (μ : Measure ℝ) : 0 ≤ mass μ := measureReal_nonneg

theorem mass_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mass (μ + ν) = mass μ + mass ν := measureReal_add_apply

theorem within_mono (h : Within μ a b) (hla : x ≤ a) (hub : b ≤ z) :
    Within μ x z := h.mono fun _ v => ⟨hla.trans v.1, v.2.trans hub⟩

theorem within_sum : Within (μ + ν) a b ↔ Within μ a b ∧ Within ν a b :=
  ae_add_measure_iff

theorem bounded_sum (hμ : Bounded μ) (hν : Bounded ν) : Bounded (μ + ν) :=
  within_sum.mpr ⟨hμ, hν⟩

theorem moment_integrable [IsFiniteMeasure μ] (h : Bounded μ) :
    Integrable (fun x : ℝ => x) μ := by
  apply (integrable_const (μ := μ) (3 / 2 : ℝ)).mono' continuous_id.aestronglyMeasurable
  exact h.mono fun x v => by simpa [Real.norm_eq_abs, abs_le, neg_div] using v

theorem dist_integrable [IsFiniteMeasure μ] (h : Bounded μ) (x : ℝ) :
    Integrable (fun y : ℝ => |x - y|) μ :=
  ((integrable_const x).sub (moment_integrable h)).abs

theorem value_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ value μ x :=
  integral_nonneg fun _ => abs_nonneg _

theorem energy_nonneg (μ ν : Measure ℝ) : 0 ≤ energy μ ν :=
  integral_nonneg (value_nonneg ν)

theorem value_continuous [IsFiniteMeasure μ] (h : Bounded μ) : Continuous (value μ) := by
  have hp : 0 ≤ mass μ := mass_pos μ
  apply LipschitzWith.continuous (K := ⟨mass μ, hp⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, value, ← MeasureTheory.integral_sub
    (dist_integrable h x) (dist_integrable h y)]
  have he := norm_integral_le_integral_norm (μ := μ) (fun z : ℝ => |x - z| - |y - z|)
  simp only [Real.norm_eq_abs] at he
  refine he.trans ?_
  have hc := integral_mono (((dist_integrable h x).sub (dist_integrable h y)).abs)
    (integrable_const |x - y|) (fun z => by
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub (x - z) (y - z))
  rw [integral_const, smul_eq_mul] at hc
  exact hc

theorem value_integrable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Bounded μ) (hν : Bounded ν) : Integrable (value ν) μ := by
  apply (integrable_const (μ := μ) (mass ν * 3)).mono' (value_continuous hν).aestronglyMeasurable
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (value_nonneg _ _)]
  have hm := integral_mono_ae (dist_integrable hν x) (integrable_const (3 : ℝ))
    (hν.mono fun y hy => show |x - y| ≤ (3 : ℝ) by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  simpa only [integral_const, smul_eq_mul, mass, value] using hm

theorem energy_add_first [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hμ : Bounded μ) (hν : Bounded ν) (hγ : Bounded γ) :
    energy (μ + ν) γ = energy μ γ + energy ν γ :=
  integral_add_measure (value_integrable hμ hγ) (value_integrable hν hγ)

theorem energy_add_second [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hμ : Bounded μ) (hν : Bounded ν) (hγ : Bounded γ) :
    energy μ (ν + γ) = energy μ ν + energy μ γ := by
  have hh : value (ν + γ) = fun x => value ν x + value γ x :=
    funext fun x => integral_add_measure (dist_integrable hν x) (dist_integrable hγ x)
  unfold energy
  rw [hh, MeasureTheory.integral_add (value_integrable hμ hν) (value_integrable hμ hγ)]

theorem energy_floor [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Bounded μ) (hν : Bounded ν)
    (hc : ∀ᵐ x ∂μ, a ≤ value ν x) : a * mass μ ≤ energy μ ν := by
  have hh := integral_mono_ae (integrable_const a) (value_integrable hμ hν) hc
  rw [integral_const, smul_eq_mul, mul_comm] at hh
  exact hh

theorem energy_lower [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Bounded μ) (hν : Bounded ν)
    (hc : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, z ≤ |x - y|) : z * (mass μ * mass ν) ≤ energy μ ν := by
  have hh : ∀ᵐ x ∂μ, mass ν * z ≤ value ν x := by
    filter_upwards [hc] with x hx
    have hm := integral_mono_ae (integrable_const z) (dist_integrable hν x) hx
    rw [integral_const, smul_eq_mul] at hm
    exact hm
  convert energy_floor hμ hν hh using 1
  ring

theorem centered_lower [IsFiniteMeasure ν] (hν : Bounded ν)
    (hm : mass ν = 1) (h0 : first ν = 0) (x : ℝ) : |x| ≤ value ν x := by
  have hh := norm_integral_le_integral_norm (μ := ν) (fun y => x - y)
  have hi : (∫ y, x - y ∂ν) = x := by
    rw [MeasureTheory.integral_sub (integrable_const x) (moment_integrable hν),
      integral_const, smul_eq_mul]
    change mass ν * x - first ν = x
    rw [hm, h0, one_mul, sub_zero]
  rw [hi] at hh
  simpa only [Real.norm_eq_abs, value] using hh

end Slab

end Directions
