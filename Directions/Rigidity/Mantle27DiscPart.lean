module

public import Directions.Rigidity.Mantle27DiscChoice

/-!
# Finite logarithmic energy passes to all nonzero restrictions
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

theorem lower_of_regular (hb : BoundedMass μ) (ha : ∀ z, RegularAt μ z)
    (hc : Continuous (potential μ)) : LowerEnergy μ (∫ z, potential μ z ∂μ) := by
  intro r hr
  rw [energy_probe hb hb hr]
  have hi : Integrable (potential μ) μ := by
    obtain ⟨_,h⟩ := hb
    exact Frost.continuous_integrable h hc
  exact integral_mono hi (probe_int hb hb hr) fun z => probe_majorizes hb hr (ha z)

theorem LowerEnergy.restrict_bound (h : LowerEnergy μ e)
    (hb : BoundedMass μ) (ha : ν ≤ μ) :
    LowerEnergy ν (energy 1 ν ν - energy 1 μ μ + e) := by
  have hn := hb.mono ha
  intro r hr
  rcases le_total 1 r with h₁|h₁
  · exact le_trans (by linarith only [h 1 zero_lt_one]) (energy_mono hn hn zero_lt_one h₁)
  have hp : 0 ≤ᵐ[μ.prod μ] (Function.uncurry (clipped 1) - Function.uncurry (clipped r)) :=
    ae_of_all _ (fun p => sub_nonneg.mpr (clipped_mono hr h₁ p.1 p.2))
  have he := integral_mono_measure (Measure.prod_mono ha ha) hp
    ((clipped_prod_int hb hb zero_lt_one).sub (clipped_prod_int hb hb hr))
  simp only [Pi.sub_apply] at he
  rw [integral_sub (clipped_prod_int hb hb zero_lt_one) (clipped_prod_int hb hb hr),
    integral_sub (clipped_prod_int hn hn zero_lt_one) (clipped_prod_int hn hn hr)] at he
  change energy 1 ν ν - energy r ν ν ≤ energy 1 μ μ - energy r μ μ at he
  linarith only [he,h r hr]

omit [IsFiniteMeasure μ] in
theorem LowerEnergy.scale (h : LowerEnergy μ e) [SFinite μ] (a : ENNReal) : LowerEnergy (a • μ) (a.toReal * (a.toReal * e)) := by
  intro r hr
  rw [energy,Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_measure,
    integral_smul_measure,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h r hr) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

theorem LowerEnergy.probability (h : LowerEnergy μ e)
    (hb : BoundedMass μ) (hm : 0 < μ K) (hk : MeasurableSet K) :
    ∃ (ν : Measure ℂ) (d : ℝ), IsProbabilityMeasure ν ∧ (∀ᵐ z ∂ν, z ∈ K) ∧ LowerEnergy ν d := by
  let a := (μ K)⁻¹
  have hs := h.restrict_bound hb (Measure.restrict_le_self (s := K))
  have he := (Measure.absolutelyContinuous_of_le (le_refl (μ.restrict K))).smul_left a
  refine ⟨_,_,?_,he.ae_le (ae_restrict_mem hk),hs.scale a⟩
  constructor
  rw [_root_.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hm.ne' (measure_ne_top _ _)

theorem choose_optimum (hb : BoundedMass μ)
    (ha : ∀ z, RegularAt μ z) (hc : Continuous (potential μ))
    (hk : IsCompact K) (hm : 0 < μ K) :
    ∃ (ν : Measure ℂ) (e : ℝ), IsProbabilityMeasure ν ∧ Optimum K ν e := by
  obtain ⟨ν,_,hp,hs,he⟩ := (lower_of_regular hb ha hc).probability hb hm hk.measurableSet
  exact optimum_exists hk hs he

end Disc

end Directions.Mantle
