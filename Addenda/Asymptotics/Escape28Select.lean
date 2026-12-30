module

public import Addenda.Asymptotics.Escape28EnergyLaw

/-!
# Removing two outer pieces of a prescribed mass from an arbitrary submeasure
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r z x t : ℝ} {μ : Measure ℝ}

instance chord_null (W : ℝ) : NullSingletonClass (chord W) := by
  constructor
  intro x
  have hd : weighted W ≪ volume := withDensity_absolutelyContinuous _ _
  exact nonpos_iff_eq_zero.mp ((show chord W {x} ≤ weighted W {x} from
    Measure.restrict_le_self _).trans_eq (hd (measure_singleton x)))

theorem law_sub (W : ℝ) (ha : 0 ≤ a) (hb : b ≤ 2) : law W a b ≤ chord W :=
  Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl

theorem mass_mono {ν : Measure ℝ} [IsFiniteMeasure ν] (h : μ ≤ ν) :
    mass μ ≤ mass ν := ENNReal.toReal_mono (by finiteness) (h _)

theorem zone (h : μ ≤ chord W) : ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 2 :=
  (law_mem W 0 2).filter_mono (ae_mono h)

theorem zone_int (h : μ ≤ chord W) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f μ := (law_int f hf W 0 2).mono_measure h

theorem restriction {a b : ℝ} (h : μ ≤ chord W) :
    μ.restrict (Ioc a b) ≤ law W a b :=
  Measure.restrict_mono Subset.rfl (h.trans Measure.restrict_le_self)

theorem full (h : μ ≤ chord W) : μ.restrict (Ioc 0 2) = μ :=
  Measure.restrict_eq_self_of_ae_mem (zone h)

theorem initial [IsFiniteMeasure μ] (h : μ ≤ chord W) : lineCDF μ 0 = 0 := by
  have hh : Iic (0:ℝ) =ᵐ[μ] ∅ :=
    (zone h).mono fun _ hx => iff_false_intro (not_le.mpr hx.1)
  exact (measureReal_congr hh).trans measureReal_empty

theorem terminal [IsFiniteMeasure μ] (h : μ ≤ chord W) : lineCDF μ 2 = mass μ := by
  apply measureReal_congr
  exact (zone h).mono fun _ hx => iff_true_intro hx.2

theorem rank_at [IsFiniteMeasure μ] (h : μ ≤ chord W) (ht : 0 ≤ t) (ht' : t ≤ mass μ) :
    ∃ x ∈ Icc (0:ℝ) 2, lineCDF μ x = t := by
  have : NullSingletonClass μ :=
    ⟨fun x => nonpos_iff_eq_zero.mp ((h _).trans_eq (measure_singleton x))⟩
  exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) (lineCDF_cont μ).continuousOn
    (show t ∈ Icc (lineCDF μ 0) (lineCDF μ 2) by rw [initial h,terminal h]; exact ⟨ht,ht'⟩)

theorem rank_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (hab : a ≤ b) :
    mass (μ.restrict (Ioc a b)) = lineCDF μ b-lineCDF μ a := by
  rw [mass,measureReal_restrict_apply MeasurableSet.univ,univ_inter,lineCDF_Ioc hab]

/-- The selected middle piece automatically remains inside [z,2-z], even
if the input is supported on a disconnected union of many intervals. -/
theorem select [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1) (hs : μ ≤ chord W)
    (hz : 0 ≤ z) (ht : 0 < t) (hm : mass μ = t+2*H W z) :
    ∃ a b : ℝ, z ≤ a ∧ a ≤ b ∧ b ≤ 2-z ∧
      mass (μ.restrict (Ioc 0 a)) = H W z ∧ mass (μ.restrict (Ioc b 2)) = H W z ∧
      mass (μ.restrict (Ioc a b)) = t ∧
      μ = μ.restrict (Ioc 0 a) + μ.restrict (Ioc b 2) + μ.restrict (Ioc a b) := by
  have hp : 0 ≤ H W z := by simpa only [H_zero] using (H_mono h).monotone hz
  obtain ⟨a,ha,ha'⟩ := rank_at hs hp (by linarith)
  obtain ⟨b,hb,hb'⟩ := rank_at hs (t := t+H W z) (by linarith) (by linarith)
  have hab : a ≤ b := by
    by_contra! he
    linarith [lineCDF_mono μ he.le]
  have hl : mass (μ.restrict (Ioc 0 a)) = H W z := by rw [rank_mass _ ha.1,ha',initial hs,sub_zero]
  have hr : mass (μ.restrict (Ioc b 2)) = H W z := by
    rw [rank_mass _ hb.2,hb',terminal hs]
    linarith
  have ha₁ : z ≤ a := by
    have hd := mass_mono (restriction (a := 0) (b := a) hs)
    rw [hl,law_mass h ha.1,H_zero,sub_zero] at hd
    exact (H_mono h).le_iff_le.mp hd
  have hb₁ : b ≤ 2-z := by
    have hd := mass_mono (restriction (a := b) (b := 2) hs)
    rw [hr,law_mass h hb.2] at hd
    apply (H_mono h).le_iff_le.mp
    rw [H_symm]
    linarith only [hd,show H W 2 = 2*H W 1 by unfold H; ring]
  refine ⟨a,b,ha₁,hab,hb₁,hl,hr,?_,?_⟩
  · rw [rank_mass _ hab,ha',hb']
    ring
  rw [add_right_comm,← Measure.restrict_union (by
    exact Set.disjoint_left.mpr fun p hp hq => hq.1.not_ge hp.2) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc ha.1 hab,← Measure.restrict_union (by
      exact Set.disjoint_left.mpr fun p hp hq => hq.1.not_ge hp.2) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hb.1 hb.2,full hs]

end Directions.BandGap.Escape28.Radial
