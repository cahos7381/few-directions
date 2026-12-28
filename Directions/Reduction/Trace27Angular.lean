module

public import Directions.Reduction.Trace27Mesh

/-!
# From the angular derivative to the inverse-radius measure
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {ν Λ : Measure ℝ} {s k l : ℝ} {X : Set ℝ}

theorem TiltData.approx [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (ht : TiltData ρ s k ν) (hk : 0 ≤ k) (e : ℚ) (he : 0 < (e:ℝ))
    (hx : Horizon X) (hg : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ X, t ≤ |x|) :
    ApproxTrace ρ s k ν (k*e) X := by
  obtain ⟨t,ht₀,hu⟩ := hg
  obtain ⟨n,hn⟩ := exists_nat_gt (t⁻¹/(e:ℝ))
  have hw (x : ℝ) (h : x ∈ X) : |x|⁻¹ ≤ n*(e:ℝ) :=
    ((inv_le_inv₀ (ht₀.trans_le (hu x h)) ht₀).mpr (hu x h)).trans
      ((div_lt_iff₀ he).mp hn).le
  have h₁ := hx.lower 0
  have h₂ := hx.upper 0
  simp only [Rat.cast_zero] at h₁ h₂
  have hm : SingleRay (X ∩ Iic 0) := by
    left
    intro x h
    exact lt_of_le_of_ne h.2 (abs_pos.mp (ht₀.trans_le (hu x h.1)))
  have hp : SingleRay (X ∩ Ioi 0) := Or.inr (fun x h => h.2)
  obtain ⟨heq,hd⟩ := mask_partition X 0
  rw [heq]
  exact (ht.on_ray hk e he n h₁ hm (fun x h => hw x h.1)).union
    (ht.on_ray hk e he n h₂ hp (fun x h => hw x h.1)) hd h₂.meas

theorem TiltData.away [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (ht : TiltData ρ s k ν) (hk : 0 ≤ k) : AwayTrace ρ s 0 (radial k ν) := by
  intro X hx hg
  refine ⟨(ht.approx hk 1 (by norm_num) hx hg).1,?_⟩
  rw [density_along hx.meas,Metric.tendsto_nhds]
  intro ε he
  have hn : 0 ≤ ν.real X := measureReal_nonneg
  obtain ⟨e,he₀,he'⟩ := rational_small one_pos (show 0 < ε/3 by positivity)
    (show 0 ≤ k*ν.real X by positivity)
  filter_upwards [(ht.approx hk e he₀ hx hg).2 _ (show 0 < ε/3 by positivity)] with h hh
  rw [Real.dist_eq]
  exact hh.trans_lt (by linarith only [he'.2,he])

theorem radial_nonzero [IsProbabilityMeasure ν] (hz : ν {0} = 0) (hk : 0 < k) :
    radial k ν ({0}:Set ℝ)ᶜ ≠ 0 := by
  intro hh
  have hu : radial k ν univ = 0 := by
    rw [← union_compl_self ({0}:Set ℝ)]
    exact measure_union_null (radial_zero hz) hh
  have h := radial_radius hz hk.le
  rw [Measure.measure_univ_eq_zero.mp hu,radius,integral_zero_measure] at h
  exact hk.ne h

theorem radial_integrable [IsFiniteMeasure (radial k ν)] (hk : 0 < k) :
    Integrable (fun x : ℝ => |x|⁻¹) ν := by
  have hf := (measure_lt_top (radial k ν) univ).ne
  rw [radial, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hf
  have h := integrable_toReal_of_lintegral_ne_top (by fun_prop) hf
  apply (h.div_const k).congr
  apply ae_of_all
  intro x
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg hk.le (abs_nonneg _)),div_eq_mul_inv]
  field_simp

theorem angular_trace [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ) (hl : DensityAt Λ s l)
    (ht : TiltData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k) :
    Integrable (fun x : ℝ => |x|⁻¹) ν ∧ OrdinarySlice ρ s 0 (radial k ν) := by
  obtain ⟨hf,he⟩ := across_origin ho hs hl (ht.away hk.le) (radial_zero hz)
    (radial_nonzero hz hk)
  exact ⟨radial_integrable hk,he⟩

theorem angular_contradiction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Measure ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsProbabilityMeasure ν]
    {R C M : ℝ} {S : Set (Measure ℝ)}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (h : CutAverages P Z (radial k ν)) (hr : OrdinaryRows P Z S l)
    (hv : ObservationBound ρ Λ) (hl : DensityAt Λ s l)
    (ht : TiltData ρ s k ν) (hz : ν {0} = 0) (hk : 0 < k)
    (hm : MinAtZero (radial k ν)) (he : l ≤ 3 / 2 * k) :
    False :=
  punctured_contradiction hs hw ho h hr hv hl (ht.away hk.le) (radial_zero hz)
    (radial_nonzero hz hk) (by rwa [radial_radius hz hk.le]) hm
      (by rwa [radial_radius hz hk.le])

end Trace
end Directions
