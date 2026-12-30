/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPaired
public import Lift30.Flows.PassageTimes

/-!
# Encoding typical rank profiles as measured crossing rows
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Flow Ω} {P : Ω → Profile} {R : Ω → CrossingRow}
  {p : Profile} {r : CrossingRow}


structure Aligned (p : Profile) (r : CrossingRow) : Prop where
  v : r.v = p.V
  rank : ∀ i j, r.rank i j = p.d.rank j i
  label : r.label = p.d.hit

structure Rows (μ : Measure Ω) (P : Ω → Profile) (R : Ω → CrossingRow) : Prop where
  v : ∀ i, Measurable fun x => (R x).v i
  rank : ∀ i j, Measurable fun x => (R x).rank i j
  label : ∀ i j, i ≠ j → Measurable fun x => (R x).label i j
  aligns : ∀ᵐ x ∂μ, Aligned (P x) (R x)

theorem to_row (ha : Tail.RankInput p.grid p.V p.U p.T)
    (hm : ∀ i j, |p.d.rank j i-i| ≤ |j|) : ∃ r, Aligned p r ∧ Nonempty r.Schedule := by
  obtain ⟨b,hb⟩ := ha.position
  obtain ⟨c,hc⟩ := ha.calendar
  let C := 2+|b|+|c|
  have hu (x : ℝ) (u : ℝ) (h : x ≤ 2*|u|+b ∨ x ≤ 2*|u|+c) : x ≤ C*(1+|u|) := by
    have h₁ : 2 ≤ C := by unfold C;linarith [abs_nonneg b,abs_nonneg c]
    rw [mul_add,mul_one]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg u)
    unfold C at *
    rcases h with h|h <;> linarith [le_abs_self b,le_abs_self c,abs_nonneg b,abs_nonneg c]
  have meet (i j : ℤ) : p.U j-p.U i = (p.V j-p.V i)*p.T (p.d.hit i j) := by
    by_cases h : i = j
    · simp [h]
    rw [ha.crossing i j h,mul_comm]
    rfl
  have near (i j : ℤ) :
      |(p.d.rank (p.d.hit i j) i:ℝ)-p.d.rank (p.d.hit i j) j| ≤ 1 := by
    by_cases h : i = j
    · simp [h]
    exact_mod_cast p.matchings.adjacent h
  let r : CrossingRow :=
    ⟨p.V,p.U,p.T,p.d.hit,fun i k => p.d.rank k i,meet,
      fun i k => by exact_mod_cast hm i k,near,C,by unfold C; positivity,
      fun i => hu _ _ (.inl (hb i)),fun k => hu _ _ (.inr (hc k))⟩
  exact ⟨r,⟨rfl,fun _ _ => rfl,rfl⟩,
    ⟨r.schedule (fun k => (p.d.bij k).1) (fun _ _ _ hi hj he => p.matchings hi hj he)⟩⟩

theorem reset_on_null {A : Ω → Prop} (ha : ∀ᵐ x ∂μ, A x) :
    ∃ T : Ω → Ω, Measurable T ∧ (∀ x, A (T x)) ∧ ∀ᵐ x ∂μ, T x = x := by
  obtain ⟨x,hx⟩ := ha.exists
  let S := toMeasurable μ {y | ¬A y}
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  refine ⟨S.piecewise (fun _ => x) id,Measurable.piecewise hs measurable_const measurable_id,?_,?_⟩
  · intro y
    by_cases hy : y ∈ S
    · rwa [Set.piecewise_eq_of_mem _ _ _ hy]
    rw [Set.piecewise_eq_of_notMem _ _ _ hy,id_eq]
    exact of_not_not fun h => hy (subset_toMeasurable _ _ h)
  have h₀ : μ S = 0 := (measure_toMeasurable _).trans (ae_iff.mp ha)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₀] with y hy
  exact Set.piecewise_eq_of_notMem _ _ _ hy

theorem build (h : LocalRowLaw F μ P) : ∃ R, Rows μ P R ∧ ∀ x, Nonempty (R x).Schedule := by
  obtain ⟨_,_,hr⟩ := h.represents
  have he : ∀ᵐ x ∂μ, ∃ r, Aligned (P x) r ∧ Nonempty r.Schedule := by
    filter_upwards [h.input,hr.agrees] with x hx ha
    exact to_row hx (fun i j => by rw [ha.1]; exact F.displacement _ _ _)
  obtain ⟨T,hT,ht,hx⟩ := reset_on_null he
  choose R ha hq using ht
  refine ⟨R,⟨?_,?_,?_,?_⟩,hq⟩
  · intro i
    simp_rw [fun x => (ha x).v]
    exact (hr.source.measurable_speed i).comp hT
  · intro i j
    simp_rw [fun x => (ha x).rank]
    exact (hr.source.rank j i).comp hT
  · intro i j hij
    simp_rw [fun x => (ha x).label]
    exact (hr.source.measurable_hit hij).comp hT
  filter_upwards [hx] with x hx'
  simpa only [hx'] using ha x

end Directions.BandGap.Lift.Passage
