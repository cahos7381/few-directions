module

public import Directions.Reduction.Trace27Wedge

/-!
# Support points see bounded mass in all open slope windows
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter BandGap Metric
open scoped Topology Classical

variable {P : ℕ → Finset ℂ} {o : ℂ} {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ}
    {p : ℝ × ℝ} {U V : Set (ℝ × ℝ)} {s w : ℝ}

def PositivePoint (ρ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :=
  ∀ U : Set (ℝ × ℝ), U ∈ 𝓝 p → 0 < ρ.real U

theorem positive_ae (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] :
    ∀ᵐ p ∂ρ, PositivePoint ρ p := by
  let T := {U ∈ planeMasks.sets | ρ U = 0}
  have ht : T.Countable := planeMasks.small.mono fun _ h => h.1
  have hz : ρ (⋃ U ∈ T,U) = 0 := (measure_biUnion_null_iff ht).mpr fun _ h => h.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
  intro U hu
  obtain ⟨V,hv,hp',hi⟩ := planeMasks.cover p U hu
  have he : ρ V ≠ 0 := fun h => hp (mem_iUnion₂.mpr ⟨V,⟨hv,h⟩,hp'⟩)
  exact (ENNReal.toReal_pos he (measure_lt_top _ _).ne).trans_le (measureReal_mono hi)

def safe (W : Set Chord.Pair) (p : ℝ × ℝ) (n : ℕ) :=
  interior {q | ∀ u ∈ ball p (Chord.precision n), (u,q) ∈ W}

theorem safe_inside (W : Set Chord.Pair) (p : ℝ × ℝ) (n : ℕ) :
    ball p (Chord.precision n) ×ˢ safe W p n ⊆ W :=
  fun _ h => interior_subset h.2 _ h.1

theorem safe_monotone (W : Set Chord.Pair) (p : ℝ × ℝ) : Monotone (safe W p) := by
  intro i j hij
  apply interior_mono
  intro q hq u hu
  have he : Chord.precision j ≤ Chord.precision i := by
    rw [← CutKernel.width_real,← CutKernel.width_real]
    exact CutKernel.width_anti hij
  exact hq u (ball_subset_ball he hu)

theorem safe_union {W : Set Chord.Pair} (hw : IsOpen W) (p : ℝ × ℝ) :
    (⋃ n,safe W p n) = Prod.mk p ⁻¹' W := by
  ext q
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    exact safe_inside W p n ⟨mem_ball_self (Chord.precision_pos n),hn⟩
  · intro hq
    obtain ⟨A,ha,B,hb,hc⟩ := mem_nhds_prod_iff.mp (hw.mem_nhds hq)
    obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp ha
    obtain ⟨n,hn⟩ := (Chord.precision_limit.eventually (eventually_lt_nhds hr)).exists
    exact ⟨n,mem_interior_iff_mem_nhds.mpr (mem_of_superset hb
      (fun v hv u hu => hc ⟨hd (ball_subset_ball hn.le hu),hv⟩))⟩

theorem wedge_mass [IsFiniteMeasure ρ] (hp : ∀ i, (P i).Nonempty)
    (hs : Sequence P) (hl : LabelUpper P Λ)
    (ht : MaskLimit planeMasks (sampleLaw o hp) atTop ρ)
    (hu : IsOpen U) (hv : IsOpen V) (hpos : 0 < ρ.real U)
    (hc : U ×ˢ V ⊆ wedge s w) (hw : 0 < w) :
    ρ.real V ≤ Λ.real (Icc (s-w) (s+w)) := by
  by_contra! h
  obtain ⟨c,h₁,h₂⟩ := exists_between h
  have hm := (ht.lower hu hpos).and ((ht.lower hv h₂).and ((hl s w hw c h₁).and hs.sample))
  obtain ⟨i,hi,hj,hk,hg⟩ := hm.exists
  exact hk.not_ge (hj.le.trans (wedge_empirical hg.regular (hp i) hu.measurableSet
    hv.measurableSet hi hc))

theorem wedge_section [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (hp : ∀ i, (P i).Nonempty)
    (hs : Sequence P) (hl : LabelUpper P Λ)
    (ht : MaskLimit planeMasks (sampleLaw o hp) atTop ρ)
    (hpos : PositivePoint ρ p) (s : ℝ) (hw : 0 < w) :
    ρ (Prod.mk p ⁻¹' wedge s w) ≤ Λ (Icc (s-w) (s+w)) := by
  rw [← safe_union (wedge_open s w),(safe_monotone _ _).measure_iUnion]
  apply iSup_le
  intro n
  apply (ENNReal.toReal_le_toReal (measure_lt_top _ _).ne (measure_lt_top _ _).ne).mp
  exact wedge_mass hp hs hl ht isOpen_ball isOpen_interior
    (hpos _ (ball_mem_nhds _ (Chord.precision_pos n))) (safe_inside _ _ n) hw

end SampleScreen

end Trace
end Directions
