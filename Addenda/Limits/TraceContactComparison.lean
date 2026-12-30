module

public import Addenda.Limits.TraceContactGerms

/-!
# Local transfer of length from a subharmonic majorant at its minimum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal Classical
variable {μ ν ξ η : Measure ℂ} {z x h a b : ℂ} {r s R A B C D δ ε : ℝ}
    {S T : Set ℂ} {F G : ℂ → ℂ} {L : ℂ × ℂ → ℂ}

theorem LengthCarried.of_ac (h : LengthCarried η) (ha : μ ≪ η) : LengthCarried μ := by
  obtain ⟨B,hb,ht⟩ := h
  exact ⟨B,hb,ha ht⟩

theorem length_of_lower_contact [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hw : ξ ≤ μ) (h : ∀ᵐ z ∂ξ, LogRegular μ z ∧ z ∈ minimumSites η G ∧
      ∃ F C, AnalyticAt ℂ F z ∧ 0 ≤ C ∧ upperContact μ η F C z) :
    LengthCarried ξ := by
  have ha : ξ ≪ η := by
    apply contact_absolute hw
    filter_upwards [h] with z hz
    exact ⟨hz.1,hz.2.1.2.1.self_of_nhds,hz.2.2⟩
  have hr : ∀ᵐ z ∂ξ, z ∈ minimumSites η G := h.mono fun _ hz => hz.2.1
  have hs := ha.restrict (minimumSites η G)
  rw [Measure.restrict_eq_self_of_ae_mem hr] at hs
  exact (local_minima_carried η G).of_ac hs

/-- Local representation of the positive part of a harmonic level difference. -/
def levelMajorant (μ η : Measure ℂ) (F G : ℂ → ℂ) (c : ℝ) (U : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ F U ∧ AnalyticOnNhd ℂ G U ∧
    ∀ z ∈ U, LogRegular η z ∧
      planeLog η z - (G z).re = max (planeLog μ z - (F z).re - c) 0

theorem levelMajorant.contact {U : Set ℂ} (hm : levelMajorant μ η F G C U)
    (hu : U ∈ 𝓝 z) (he : planeLog μ z - (F z).re = C) :
    z ∈ minimumSites η G ∧ upperContact μ η (fun x => F x - G x) 1 z := by
  have hz := mem_of_mem_nhds hu
  have hz' := (hm.2.2 z hz).2
  rw [he,sub_self,max_self] at hz'
  refine ⟨⟨hm.2.1 z hz,?_,?_⟩,?_⟩
  · filter_upwards [hu] with x hx
    exact (hm.2.2 x hx).1
  · change ∀ᶠ x in 𝓝 z, planeLog η z - (G z).re ≤ planeLog η x - (G x).re
    filter_upwards [hu] with x hx
    rw [hz',(hm.2.2 x hx).2]
    exact le_max_right _ _
  · change ∀ᶠ x in 𝓝 z, planeLog μ x - (F x - G x).re - 1*planeLog η x ≤
      planeLog μ z - (F z - G z).re - 1*planeLog η z
    filter_upwards [hu] with x hx
    have hh : planeLog μ x - (F x).re - C ≤ planeLog η x - (G x).re :=
      (le_max_left _ _).trans_eq (hm.2.2 x hx).2.symm
    simp only [sub_re,one_mul]
    linarith

theorem levelMajorant.carried {U : Set ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hm : levelMajorant μ η F G C U) (hu : IsOpen U) (hs : MeasurableSet S)
    (he : ∀ z ∈ S, z ∈ U ∧ LogRegular μ z ∧ planeLog μ z - (F z).re = C) :
    LengthCarried (μ.restrict S) := by
  apply length_of_lower_contact (η:=η) (G:=G) Measure.restrict_le_self
  apply ae_restrict_of_forall_mem hs
  intro z hz
  obtain ⟨ha,hb,hc⟩ := he z hz
  obtain ⟨hd,hf⟩ := hm.contact (hu.mem_nhds ha) hc
  exact ⟨hb,hd,fun x => F x - G x,1,(hm.1 z ha).sub (hm.2.1 z ha),le_rfl.trans zero_le_one,hf⟩

theorem levelMajorant.zero {U : Set ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hm : levelMajorant μ η F G C U) (hu : IsOpen U) (hs : MeasurableSet S)
    (he : ∀ z ∈ S, z ∈ U ∧ LogRegular μ z ∧ planeLog μ z - (F z).re = C)
    (hd : LengthDiffuse μ) : μ S = 0 := by
  obtain ⟨B,hb,hh⟩ := hm.carried hu hs he
  rw [Measure.restrict_apply' hs] at hh
  have ht : μ (⋃ n, B n) = 0 := measure_iUnion_null fun n => hd _ (hb n)
  refine measure_mono_null ?_ (measure_union_null ht hh)
  intro x hx
  by_cases hn : x ∈ ⋃ n, B n
  · exact Or.inl hn
  exact Or.inr ⟨hn,hx⟩

end BandGap

end Directions
