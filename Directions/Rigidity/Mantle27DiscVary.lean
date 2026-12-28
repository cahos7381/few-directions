module

public import Directions.Rigidity.Mantle27DiscBlend

/-!
# The capacity maximizer bounds its potential on every finite-energy measure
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

theorem quadratic_gain {δ : ℝ} (hδ : 0 < δ) (e c : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 1, e < (1-t)^2 * e + 2*t*(1-t)*(e+δ) + t^2*c := by
  have hm : Tendsto (fun t : ℝ => 2*δ + t*(c-e-2*δ)) (𝓝[>] 0) (𝓝 (2*δ)) := by
    have hc : Continuous (fun t : ℝ => 2*δ+t*(c-e-2*δ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hx : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,hp⟩ := (hx.and
    (hm.eventually (lt_mem_nhds (show 0 < 2*δ by positivity)))).exists
  refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
  linarith only [mul_pos ht.1 hp]

omit [IsFiniteMeasure ν] [IsFiniteMeasure ρ] in
theorem Optimum.cross [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : Optimum K ν e) (hs : ∀ᵐ z ∂ρ, z ∈ K) (hρ : LowerEnergy ρ c)
    {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ energy r ρ ν < e+δ := by
  by_contra! hn
  obtain ⟨t,ht,hh⟩ := quadratic_gain hδ e c
  have := blend_probability (μ := ν) (ν := ρ) ht
  apply hh.not_ge
  apply h.best _ (blend_carried h.carried hs t)
  intro r hr
  rw [energy_blend h.compact h.carried hs hr ht]
  have hp : 0 ≤ 2*t*(1-t) := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.lower r hr) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hn r hr) hp)) (mul_le_mul_of_nonneg_left (hρ r hr) (sq_nonneg _))

omit [IsFiniteMeasure ν] in
theorem Optimum.ae_cross [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hb : BoundedMass μ) (hμ : LowerEnergy μ c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ z ∂μ.restrict K, ∃ r : ℝ, 0 < r ∧ probe r ν z < e+δ := by
  let S := ⋂ r : ↥(Ioi (0:ℝ)), {z | e+δ ≤ probe r.val ν z}
  have hs : IsClosed S := isClosed_iInter fun r =>
    isClosed_le continuous_const (h.bounded.clipped_continuous r.property)
  have he : μ (S ∩ K) = 0 := by
    by_contra! hm
    obtain ⟨ρ,d,hp,ht,hρ⟩ := hμ.probability hb (pos_iff_ne_zero.mpr hm)
      (hs.inter h.compact.isClosed).measurableSet
    obtain ⟨r,hr,hq⟩ := h.cross (ht.mono fun _ hx => hx.2) hρ hδ
    have hρ' := BoundedMass.of_compact h.compact (ht.mono fun _ hx => hx.2)
    have hl : ∀ᵐ z ∂ρ, e+δ ≤ probe r ν z := ht.mono (fun _ hx => mem_iInter.mp hx.1 ⟨r,hr⟩)
    apply hq.not_ge
    rw [energy_probe hρ' h.bounded hr]
    simpa using integral_mono_ae (integrable_const _) (probe_int hρ' h.bounded hr) hl
  have hn : μ.restrict K S = 0 := by rwa [Measure.restrict_apply hs.measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with z hz
  by_contra! hu
  exact hz (mem_iInter.mpr fun r => hu r.val r.property)

end Disc

end Directions.Mantle
