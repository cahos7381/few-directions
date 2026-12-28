module

public import Directions.Rigidity.Mantle27DiscPart
public import Directions.Rigidity.Mantle27DiscCapacity

/-!
# Convex perturbation of a regularized logarithmic energy
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

def blend (μ ν : Measure ℂ) (t : ℝ) :=
  ENNReal.ofReal (1-t) • μ + ENNReal.ofReal t • ν

instance blend_finite : IsFiniteMeasure (blend μ ν t) := by
  constructor
  rw [blend,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  finiteness

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem blend_probability [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : t ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (blend μ ν t) := by
  constructor
  rw [blend,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,ENNReal.ofReal_one]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem blend_carried (hμ : ∀ᵐ z ∂μ, z ∈ K) (hν : ∀ᵐ z ∂ν, z ∈ K) (t : ℝ) :
    ∀ᵐ z ∂blend μ ν t, z ∈ K :=
  ae_add_measure_iff.mpr
    ⟨((Measure.absolutelyContinuous_of_le (le_refl μ)).smul_left _).ae_le hμ,
     ((Measure.absolutelyContinuous_of_le (le_refl ν)).smul_left _).ae_le hν⟩

theorem energy_blend_left (hμ : BoundedMass μ) (hν : BoundedMass ν) (hρ : BoundedMass ρ)
    (hr : 0 < r) (ht : t ∈ Icc (0:ℝ) 1) :
    energy r (blend μ ν t) ρ = (1-t)*energy r μ ρ + t*energy r ν ρ := by
  have h₁ := (clipped_prod_int hμ hρ hr).smul_measure
    (ENNReal.ofReal_ne_top (r := 1-t))
  have h₂ := (clipped_prod_int hν hρ hr).smul_measure (ENNReal.ofReal_ne_top (r := t))
  rw [energy,blend,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    integral_add_measure h₁ h₂,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),ENNReal.toReal_ofReal ht.1,smul_eq_mul,smul_eq_mul]
  rfl

theorem energy_blend (hk : IsCompact K)
    (h₁ : ∀ᵐ z ∂μ, z ∈ K) (h₂ : ∀ᵐ z ∂ν, z ∈ K)
    (hr : 0 < r) (ht : t ∈ Icc (0:ℝ) 1) :
    energy r (blend μ ν t) (blend μ ν t) =
      (1-t)^2*energy r μ μ + 2*t*(1-t)*energy r ν μ + t^2*energy r ν ν := by
  have hμ := BoundedMass.of_compact hk h₁
  have hν := BoundedMass.of_compact hk h₂
  have hρ := BoundedMass.of_compact hk (blend_carried h₁ h₂ t)
  rw [energy_blend_left hμ hν hρ hr ht,energy_symm hμ hρ hr,energy_symm hν hρ hr,
    energy_blend_left hμ hν hμ hr ht,energy_blend_left hμ hν hν hr ht,energy_symm hμ hν hr]
  ring

end Disc

end Directions.Mantle
