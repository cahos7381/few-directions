/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageRows
public import Lift30.Flows.PassageTest

/-!
# An empirical law of speed and local horizontal position
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} 
  {F : Flow Ω} {P : Ω → Profile} {R : Ω → CrossingRow}
  {p : Profile} {r : CrossingRow}

variable {E : Type*} [NormedField E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {V : Ω → ℤ → E} {η : Ω → ProbabilityMeasure (ℝ × E)}
  {Q : ∀ x, (R x).Schedule} {c : ℕ → ℝ × E} {n : ℕ} {k : ℕ × ℕ}


def paint (P : Ω → Profile) (V : Ω → ℤ → E) (x : Ω) (i : ℤ) :=
  ((P x).V i,V x i)

def rootPaint (P : Ω → Profile) (V : Ω → ℤ → E) (x : Ω) := paint P V x 0

structure Population (μ : Measure Ω) (F : Flow Ω) (P : Ω → Profile) (V : Ω → ℤ → E)
    (η : Ω → ProbabilityMeasure (ℝ × E)) : Prop where
  rows : LocalRowLaw F μ P
  stable : StableHorizontal F μ V
  law : SpatialLaw μ F.space (rootPaint P V) η

omit [NormedField E] [BorelSpace E] [ProperSpace E] in
theorem paint_measurable (h : LocalRowLaw F μ P) (he : StableHorizontal F μ V) (i : ℤ) :
    Measurable (fun x => paint P V x i) := by
  obtain ⟨_,_,e⟩ := h.represents
  exact (e.source.measurable_speed i).prodMk (he.measurable i)

theorem population [IsFiniteMeasure μ] (h : LocalRowLaw F μ P) (he : StableHorizontal F μ V) :
    ∃ η, Population μ F P V η := by
  have hm : Measurable (rootPaint P V) := paint_measurable h he 0
  obtain ⟨η,hη⟩ := spatial_law h.stationary.space hm
  exact ⟨η,h,he,hη⟩

namespace Population
variable (h : Population μ F P V η)
include h

theorem moved (t a : ℤ) :
    ∀ᵐ x ∂μ, ∀ i, paint P V (F.root x t a) (F.relabel x t a i) = paint P V x i := by
  obtain ⟨_,_,e⟩ := h.rows.represents
  filter_upwards [e.shifts t a,h.stable.shift t a] with x hx he i
  exact Prod.ext (congrArg Neg.neg (hx.drift (e.ready x) i)) (he i)

theorem translated (a : ℤ) :
    ∀ᵐ x ∂μ, ∀ i, paint P V (F.space.move a x) i = paint P V x (a+i) := by
  filter_upwards [h.moved 0 a] with x hx i
  simpa only [Flow.relabel_apply,Flow.initial,add_sub_cancel_left,Flow.root,F.time.zero] using hx (a+i)

theorem orbit :
    ∀ᵐ x ∂μ, ∀ i, paint P V x i = rootPaint P V (F.space.move i x) := by
  filter_upwards [ae_all_iff.mpr h.translated] with x hx i
  exact ((hx i 0).trans (by rw [add_zero])).symm

theorem bounded :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(η x : Measure (ℝ × E)), |y.1| ≤ 1 :=
  h.law.ae (A := {y | |y.1| ≤ 1})
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)
    (h.rows.input.mono fun _ he => he.speed 0)

theorem support :
    ∀ᵐ x ∂μ, ∀ i, paint P V x i ∈ fullPoints (η x : Measure (ℝ × E)) := by
  have hs (i : ℤ) := (h.rows.stationary.space i).quasiMeasurePreserving.ae h.law.root
  filter_upwards [h.orbit,ae_all_iff.mpr hs] with x he hh i
  have hw := hh i
  rw [h.law.fixed,Measure.mem_support_iff_forall] at hw
  rw [he]
  exact hw

theorem law_limit :
    ∀ᵐ x ∂μ, Tendsto (LatticeGap.rankLaw (paint P V x)) atTop (𝓝 (η x)) := by
  filter_upwards [h.orbit,h.law.convergence] with x he hh
  exact hh.centered he

theorem diffuse [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, AtomlessAxis (η x : Measure (ℝ × E)) ∧
      ∀ y : E, ∀ᵐ p ∂(η x : Measure (ℝ × E)), p.2 ≠ y := by
  have hm : Measurable (rootPaint P V) := paint_measurable h.rows h.stable 0
  have ht := h.rows.stationary.space
  apply Eventually.and
  · refine h.law.diffuse ht hm continuous_fst ?_
    filter_upwards [h.orbit,h.rows.input] with x he hi i j hij
    simp only [← F.space.nat_move,← he] at hij
    exact Int.ofNat_injective (hi.injective hij)
  refine h.law.diffuse ht hm continuous_snd ?_
  filter_upwards [h.orbit,h.stable.injective] with x he hi i j hij
  simp only [← F.space.nat_move,← he] at hij
  exact Int.ofNat_injective (hi hij)

end Population

end Directions.BandGap.Lift.Passage
