module

public import Directions.Rigidity.Trace27ScreenAtom

/-!
# A singleton always satisfies every proportional row test
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}
variable {α β γ : Measure ℝ}

theorem same_point_zero (ha : ∀ᵐ y ∂α,y = x) (hb : ∀ᵐ y ∂β,y = x) :
    energy α β = 0 := by
  rw [energy,← integral_zero ℝ ℝ]
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  rw [value,← integral_zero ℝ ℝ]
  apply integral_congr_ae
  filter_upwards [hb] with z hz
  simp [hy,hz]

theorem smul_le (hr : r ≤ 1) (γ : Measure ℝ) : ENNReal.ofReal r • γ ≤ γ := by
  apply Measure.le_iff.mpr
  intro K _
  rw [smul_apply,smul_eq_mul]
  exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr hr) _).trans_eq (one_mul _)

theorem one_point_pass [IsFiniteMeasure α] [IsFiniteMeasure β]
    (ha : ∀ᵐ y ∂α,y = x) (hb : ∀ᵐ y ∂β,y = x) (hc : ∀ᵐ y ∂γ,y = x)
    (hl : 0 ≤ L) (hr : r ∈ Icc (0:ℝ) 1) :
    PassAt L γ α β (r * (mass α + mass β)) := by
  let ν := ENNReal.ofReal r • (α+β)
  have hn : ν ≤ α+β := smul_le hr.2 _
  have hd : ∀ᵐ y ∂α+β,y = x := ae_add_measure_iff.mpr ⟨ha,hb⟩
  have hν : ∀ᵐ y ∂ν,y = x := hd.filter_mono (ae_mono hn)
  have hδ : ∀ᵐ y ∂α+β-ν,y = x := hd.filter_mono (ae_mono Measure.sub_le)
  refine ⟨ν,hn,?_,?_⟩
  · rw [← mass_add,mass,mass,Measure.real,Measure.real]
    unfold ν
    rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.1]
  rw [same_point_zero hν hc,same_point_zero hν hδ,zero_add]
  exact add_nonneg (mul_nonneg hl (mul_nonneg hr.1 (add_nonneg (mass_pos _) (mass_pos _))))
    (div_nonneg (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)) (by norm_num))

theorem screened_pass [IsFiniteMeasure γ] {a b c d : ℝ}
    (hs : WindowScreen {γ}) (hb : InBox γ H)
    (hl : 0 ≤ L) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : encode L γ ∈ closedPass H r (Ioc a b) (Ioc c d)) :
    OneTest L r (Ioc a b) (Ioc c d) γ := by
  by_cases h : ∀ x : ℝ, γ {x} = 0
  · have : NullSingletonClass γ := ⟨h⟩
    exact closedPass_elim hb ht
  push Not at h
  obtain ⟨x,hx⟩ := h
  have ha := atom_singleton hs hx
  exact one_point_pass (ae_restrict_of_ae ha) (ae_restrict_of_ae ha) ha hl hr

end LayerBridge

end Trace
end Directions
