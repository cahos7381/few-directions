module

public import Directions.Rotation.Kinetic27Short

/-!
# Absolutely continuous majorants and representatives of mass ranks
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} {Λ γ σ : Measure ℝ} {s a x R : ℝ}

theorem Setting.clock [IsFiniteMeasure Λ] (h : Setting ρ Λ γ R) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ ≪ volume ∧ ObservationBound ρ σ ∧
      (∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) ∧ mass σ ≤ mass Λ := by
  obtain ⟨G,hg,ha,_,hn⟩ := CutKernel.full_ac_domain Λ
  have he : ∀ᵐ s : ℝ, s ∈ G := ae_iff.mpr hn
  have hd : γ ≤ Λ.restrict G := by
    have ht := Measure.restrict_mono (Subset.refl G) h.dominated
    rwa [Measure.restrict_eq_self_of_ae_mem (h.ac.ae_le he)] at ht
  refine ⟨Λ.restrict G,inferInstance,ha,?_,?_,?_⟩
  · filter_upwards [h.observed] with p hp
    exact fun W hw => (hp W hw).trans (ENNReal.toReal_mono (by finiteness) (hd W))
  · filter_upwards [Λ.rnDeriv_restrict volume hg,he] with s hs h
    simp only [lineDensity,hs,indicator_of_mem h]
  exact ENNReal.toReal_mono (by finiteness) (Measure.restrict_le_self univ)

/-- A representative can be chosen separately at each parameter. -/
def rankLine (ρ : Measure Plane) (s x : ℝ) : ℝ :=
  Classical.epsilon (fun b : ℝ => level ρ s b = x)

variable [IsProbabilityMeasure ρ]

theorem level_mem (ρ : Measure Plane) [IsProbabilityMeasure ρ] (s a : ℝ) :
    level ρ s a ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

theorem Setting.rank_exists (h : Setting ρ Λ γ R) (s : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ a : ℝ, level ρ s a = x := by
  let μ := ρ.map (intercept s)
  have hn : NullSingletonClass μ := by
    constructor
    intro a
    rw [show μ = _ from rfl,Measure.map_apply (intercept_measurable _) (measurableSet_singleton _)]
    exact h.lines _ _
  let T := R+|s| * R
  have ht : 0 ≤ T := add_nonneg h.nonneg (mul_nonneg (abs_nonneg _) h.nonneg)
  have hb : InBox μ T := by
    unfold InBox
    apply (ae_map_iff (intercept_measurable s).aemeasurable (p := fun x => x ∈ Icc (-T) T)
      measurableSet_Icc).mpr
    filter_upwards [h.horiz,h.vert] with p hp hq
    apply abs_le.mp
    rw [intercept]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hq (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  have hm : mass μ = 1 := by
    rw [mass,show μ = _ from rfl,map_measureReal_apply (intercept_measurable _) MeasurableSet.univ,
      preimage_univ,probReal_univ]
  have hx' : x ∈ Icc (lineCDF μ (-T-1)) (lineCDF μ T) := by
    rw [lineCDF_below hb (by linarith),lineCDF_above hb le_rfl,hm]
    exact hx
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc (by linarith : -T-1 ≤ T)
    (lineCDF_cont μ).continuousOn hx'
  rw [lineCDF,show μ = _ from rfl,map_measureReal_apply (intercept_measurable _) measurableSet_Iic]
    at ha
  exact ⟨a,ha⟩

theorem Setting.rank (h : Setting ρ Λ γ R) (s : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    level ρ s (rankLine ρ s x) = x := Classical.epsilon_spec (h.rank_exists s hx)

theorem Setting.rank_turn_zero [IsFiniteMeasure Λ] (h : Setting ρ Λ γ R) (s a : ℝ) :
    turn ρ s (rankLine ρ s (level ρ s a)) s a = 0 := by
  rw [turn_same h.lowered_observe,h.rank _ (level_mem _ _ _),sub_self,abs_zero]

end Directions.Kinetic
