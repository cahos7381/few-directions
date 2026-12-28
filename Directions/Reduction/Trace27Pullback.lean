module

public import Directions.Reduction.Trace27Jacobian

/-!
# Exact pullback of a gated chord to the original plane
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

variable {s b h d R T : ℝ} {p : Pair} {U : Set (ℝ × ℝ)}

def axes (p : Pair) := (p.1.1,p.2.1)
def direction (p : Pair) := slopeOf p.1 p.2
def offset (p : Pair) := intercept (direction p) p.1

def window (s b h : ℝ) := {p : Pair | |direction p-s| < h ∧ |offset p-b| < h}
def tube (T : ℝ) := (univ : Set ℝ) ×ˢ Ioc (-T) T

def physical (s b h : ℝ) (U : Set (ℝ × ℝ)) :=
  ((axes ⁻¹' U) ∩ window s b h).indicator (fun p => (len (axes p))⁻¹)

theorem measurable_direction : Measurable direction := by unfold direction slopeOf; fun_prop

theorem measurable_axes : Measurable axes := by unfold axes; fun_prop

theorem measurable_window (s b h : ℝ) : MeasurableSet (window s b h) := by
  change MeasurableSet ({p | |direction p-s| < h} ∩ {p | |offset p-b| < h})
  unfold offset intercept direction slopeOf
  apply MeasurableSet.inter <;> apply measurableSet_lt <;> fun_prop

theorem physical_measurable (s b h : ℝ) (hu : MeasurableSet U) :
    Measurable (physical s b h U) := by
  apply Measurable.indicator _ ((measurable_axes hu).inter (measurable_window _ _ _))
  unfold len axes
  fun_prop

theorem physical_nn (s b h : ℝ) (U : Set (ℝ × ℝ)) (p : Pair) : 0 ≤ physical s b h U p :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (abs_nonneg _)) p

theorem physical_le (hd : 0 < d) (hg : Gap d U) (s b h : ℝ) (p : Pair) :
    physical s b h U p ≤ d⁻¹ := by
  unfold physical
  by_cases hp : p ∈ (axes ⁻¹' U) ∩ window s b h
  · rw [indicator_of_mem hp]
    exact (inv_le_inv₀ (hd.trans_le (hg _ hp.1)) hd).mpr (hg _ hp.1)
  · rw [indicator_of_notMem hp]
    positivity

def both (s b h : ℝ) := Prod.map (zoomPoint s b h) (zoomPoint s b h)

theorem both_meas (s b h : ℝ) : Measurable (both s b h) := by
  unfold both
  exact (zoom_measurable _ _ _).prodMap (zoom_measurable _ _ _)

theorem axis_ne (hd : 0 < d) (hg : Gap d U) (hp : axes p ∈ U) : p.2.1 ≠ p.1.1 :=
  sub_ne_zero.mp (abs_pos.mp (hd.trans_le (hg _ hp)))

theorem both_formulas (hh : 0 < h) (hne : p.2.1 ≠ p.1.1) :
    incline (axes p) (split (both s b h p)).2 = (direction p-s)/h ∧
    shift (axes p) (split (both s b h p)).2 = (offset p-b)/h := by
  have he : incline (axes p) (split (both s b h p)).2 = (direction p-s)/h := by
    simp only [incline,axes,split,both,Prod.map_fst,Prod.map_snd,zoomPoint,intercept,
      direction,slopeOf]
    field_simp [sub_ne_zero.mpr hne]
    ring
  refine ⟨he,?_⟩
  rw [shift,he]
  simp only [axes,split,both,Prod.map_fst,Prod.map_snd,zoomPoint,offset,intercept]
  field_simp
  ring

theorem both_gate (hh : 0 < h) (hne : p.2.1 ≠ p.1.1) :
    split (both s b h p) ∈ gate ↔ p ∈ window s b h := by
  obtain ⟨hu,hv⟩ := both_formulas (s := s) (b := b) hh hne
  change (split (both s b h p)).2 ∈ box (axes p) ↔
    |direction p-s| < h ∧ |offset p-b| < h
  rw [box_iff (x := axes p) hne,hu,hv,abs_div,abs_div,abs_of_pos hh,div_lt_one hh,
    div_lt_one hh]

theorem pull_readout (hh : 0 < h) (hd : 0 < d) (hg : Gap d U) (h₁ : |p.1.1| ≤ R)
    (h₂ : |p.2.1| ≤ R) (ht : 1 + R ≤ T) :
    (tube T ×ˢ tube T).indicator (fun z => readout U (split z)) (both s b h p) =
      physical s b h U p := by
  by_cases hx : axes p ∈ U
  · have hn := axis_ne hd hg hx
    by_cases hw : p ∈ window s b h
    · have hb := (both_gate hh hn).mpr hw
      have he := box_depth (x := axes p) hn h₁ h₂ ht hb
      have hd' : both s b h p ∈ tube T ×ˢ tube T := ⟨⟨trivial,he.1⟩,⟨trivial,he.2⟩⟩
      rw [indicator_of_mem hd',readout,indicator_of_mem
        (show split (both s b h p) ∈ (Prod.fst ⁻¹' U) ∩ gate from ⟨hx,hb⟩),
        physical,indicator_of_mem (show p ∈ (axes ⁻¹' U) ∩ window s b h from ⟨hx,hw⟩)]
      rfl
    · have hn' : split (both s b h p) ∉ (Prod.fst ⁻¹' U) ∩ gate :=
        fun h' => hw ((both_gate hh hn).mp h'.2)
      rw [physical,indicator_of_notMem (show p ∉ (axes ⁻¹' U) ∩ window s b h from fun h' => hw h'.2)]
      by_cases hmem : both s b h p ∈ tube T ×ˢ tube T
      · rw [indicator_of_mem hmem,readout,indicator_of_notMem hn']
      · exact indicator_of_notMem hmem _
  · have hn' : split (both s b h p) ∉ (Prod.fst ⁻¹' U) ∩ gate := fun h' => hx h'.1
    rw [physical,indicator_of_notMem (show p ∉ (axes ⁻¹' U) ∩ window s b h from fun h' => hx h'.1)]
    by_cases hmem : both s b h p ∈ tube T ×ˢ tube T
    · rw [indicator_of_mem hmem,readout,indicator_of_notMem hn']
    · exact indicator_of_notMem hmem _

end Chord

end Trace
end Directions
