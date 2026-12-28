module

public import Directions.Rigidity.BandGapAbsoluteMass

/-!
# The countable union over positive horizontal separations recovers the full pair law
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}

variable {S T : Set ℝ}


theorem distant_absolute_all [IsProbabilityMeasure μ] [IsFiniteMeasure γ]
    [NullSingletonClass γ] (hK : IsCompact K) (hB : ∀ p ∈ K, |p.re| ≤ B)
    (hv : ∀ p ∈ K, μ.map (slope p) ≤ γ)
    (hf : ∀ᵐ e ∂pairSlopes μ, FlatAngle γ e) (ha : 0 < a) :
    distantSlopes μ K a ≪ volume := by
  let c := min 1 (a/(2*|B|+1))
  have h₀ : 0 < c := by positivity
  have h₁ : 2*B*c ≤ a := by
    have hx := (le_div_iff₀ (show 0 < 2*|B|+1 by positivity)).mp
      (show c ≤ a/(2*|B|+1) from min_le_right _ _)
    have he := mul_le_mul_of_nonneg_right (show 2*B ≤ 2*|B|+1 by linarith [le_abs_self B]) h₀.le
    linarith
  exact distant_absolute hK hB hv ha (min_le_left _ _) h₀ h₁
    ((Measure.absolutelyContinuous_of_le (distant_le_pair μ K a)).ae_le hf)

theorem pair_absolute_of_distant [IsFiniteMeasure μ] (hd : XDiffuse μ)
    (hk : ∀ᵐ p ∂μ, p ∈ K) (h : ∀ a : ℝ, 0 < a → distantSlopes μ K a ≪ volume) :
    pairSlopes μ ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hz
  have h₁ (q : PosRat) : μ.prod μ
      ((fun w => slope w.1 w.2) ⁻¹' S ∩ distantPairs K (ratVal q)) = 0 := by
    rw [← distant_apply μ K _ hs]
    exact h _ q.property hz
  have h₂ : ∀ᵐ w ∂μ.prod μ, ∀ q : PosRat,
      w ∉ (fun w => slope w.1 w.2) ⁻¹' S ∩ distantPairs K (ratVal q) := by
    refine ae_all_iff.mpr fun q => ?_
    simp only [ae_iff,not_not]
    exact h₁ q
  rw [pairSlopes,Measure.map_apply slope_joint_measurable hs]
  have hx : ∀ᵐ w ∂μ.prod μ, slope w.1 w.2 ∉ S := by
    filter_upwards [h₂,Measure.quasiMeasurePreserving_fst.ae hk,
      Measure.quasiMeasurePreserving_snd.ae hk,slope_data_line_ae hd]
      with w hw hp hq hne hS
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (observer_distance hne)
    exact hw ⟨a,ha⟩ ⟨hS,hp,hq,ha'.le⟩
  simp only [ae_iff,not_not] at hx
  exact hx

end BandGap

end Directions
