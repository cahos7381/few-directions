module

public import Directions.Rotation.Kinetic27Budget

/-!
# A direction budget from controlled rotating cuts
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsProbabilityMeasure ρ] {Λ γ σ : Measure ℝ}
    [IsFiniteMeasure Λ] [IsFiniteMeasure σ] {s t x y a b R : ℝ}

omit [IsFiniteMeasure Λ] in
theorem Setting.endpoint_cost (h : Setting ρ Λ γ R) (ho : ObservationBound ρ σ)
    (hc : σ ≪ volume) (s t : ℝ) :
    EndpointCost (h.motion ho hc) s t (2*σ.real (Ioc s t)ᶜ) := by
  intro x y hx hy
  have hu := endpoints ho h.axes s (rankLine ρ s x) t (rankLine ρ t y)
  rwa [h.rank s hx,h.rank t hy] at hu

theorem expanding (σ : Measure ℝ) [IsFiniteMeasure σ] :
    Tendsto (fun n : ℕ => σ.real (Ioc (-(n:ℝ)) n)) atTop (𝓝 (mass σ)) := by
  let S (n : ℕ) := Ioc (-(n:ℝ)) n
  have hm : Monotone S := fun _ _ h =>
    Ioc_subset_Ioc (neg_le_neg (by exact_mod_cast h)) (by exact_mod_cast h)
  have hu : ⋃ n : ℕ, S n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  have ht := tendsto_measure_iUnion_atTop (μ := σ) hm
  rw [hu] at ht
  exact (ENNReal.tendsto_toReal (by finiteness)).comp ht

theorem Setting.budget (h : Setting ρ Λ γ R) (ho : ObservationBound ρ σ) (hc : σ ≪ volume)
    (hl : ∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) (hb : 45961/69880 < b) :
    1 ≤ b*mass σ := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have hr := h.regular ho hc ha hab hl
  have hn : ∀ᶠ n : ℕ in atTop,
      1 ≤ b*σ.real (Ioc (-(n:ℝ)) n) + 2*(mass σ-σ.real (Ioc (-(n:ℝ)) n)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h₀ : -(n:ℝ) < n := by
      have h' : 0 < (n:ℝ) := by exact_mod_cast hn
      linarith
    have ht := hr.budget (lt_trans (by norm_num) ha) (lt_trans (by norm_num) hb) h₀
      (h.endpoint_cost ho hc _ _)
    rw [measureReal_compl measurableSet_Ioc,lineCDF_Ioc h₀.le] at ht
    rw [lineCDF_Ioc h₀.le]
    exact ht
  have hm := expanding σ
  have ht := (hm.const_mul b).add ((hm.const_sub (mass σ)).const_mul 2)
  rw [sub_self,mul_zero,add_zero] at ht
  exact ge_of_tendsto ht hn

/-- In fact it is the absolutely continuous part of the budget that must
cover the entire one-dimensional constant. -/
theorem Setting.sharp_ac (h : Setting ρ Λ γ R) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ ≪ volume ∧ ObservationBound ρ σ ∧
      69880/45961 ≤ mass σ ∧ mass σ ≤ mass Λ := by
  obtain ⟨σ,hσ,hc,ho,hl,hm⟩ := h.clock
  refine ⟨σ,hσ,hc,ho,?_,hm⟩
  have ht : Tendsto (fun b : ℝ => b*mass σ) (𝓝[>] (45961/69880:ℝ))
      (𝓝 (45961/69880*mass σ)) :=
    (continuous_id'.mul continuous_const).continuousWithinAt
  have hg := ge_of_tendsto ht (show ∀ᶠ b : ℝ in 𝓝[>] (45961/69880:ℝ), 1 ≤ b*mass σ from
    eventually_mem_nhdsWithin.mono fun _ hb => h.budget ho hc hl hb)
  linarith only [hg]

theorem Setting.lower_bound (h : Setting ρ Λ γ R) :
    69880/45961 ≤ mass Λ := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := h.sharp_ac
  exact h₁.trans h₂

theorem impossible (h : Setting ρ Λ γ R) (hm : mass Λ ≤ 3801/2500) : False := by
  linarith only [h.lower_bound,hm]

end Directions.Kinetic
