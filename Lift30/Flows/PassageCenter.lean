/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageIntensity

/-!
# Centering by a conditional expectation on a two-sided axis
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


variable [IsFiniteMeasure μ]

theorem stationary_center {U : Axis Ω} {g : Ω → ℝ} {f : Ω → ℤ → ℝ}
    (hu : U.Preserves μ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (hf : ∀ i, Measurable fun x => f x i)
    (he : ∀ᵐ x ∂μ, ∀ i, f x i = g (U.move i x) - upper U.pos g x) :
    StationaryTest μ f := by
  refine ⟨hf,⟨1+1,by norm_num,?_⟩,?_,?_⟩
  · filter_upwards [he] with x hx i
    rw [hx]
    exact (abs_sub ..).trans (add_le_add (hb _) (abs_upper_le hb _ _))
  · intro i
    refine ⟨_,hu i,?_⟩
    filter_upwards [he,(hu i).quasiMeasurePreserving.ae he] with x hx hy j
    rw [hx,hy,Axis.move_fixed _ (upper_invariant hb U.pos),← U.add,add_comm]
  filter_upwards [he,pointwise (T := U.pos) (hu 1) hg hb] with x hx ha
  have ht := ha.sub_const (upper U.pos g x)
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  simp only [forwardMean,zero_add,hx,U.nat_move,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_eq_inv_mul,
    birkhoffAverage,birkhoffSum,smul_eq_mul]
  rw [mul_sub,inv_mul_cancel_left₀ (by positivity : (H:ℝ) ≠ 0)]

def singleTest (c : ℕ → ℝ × E) (n l : ℕ) : BoundedContinuousFunction (ℝ × E) ℝ :=
  .mkOfBound ⟨_,continuous_markWeight c n l⟩ 2 fun a b => by
    rw [Real.dist_eq]
    exact (abs_sub ..).trans ((add_le_add (markWeight_bound _ _ _ _)
      (markWeight_bound _ _ _ _)).trans (by norm_num))

def lawMeasure (η : Ω → ProbabilityMeasure (ℝ × E)) (x : Ω) := (η x : Measure (ℝ × E))

theorem Rows.center_row (h : Rows μ P R) (m : Population μ F P V η) (l : ℕ) :
    StationaryTest μ (rowTest R V (lawMeasure η) c n l) := by
  have hg : Measurable (markWeight c n l ∘ rootPaint P V) :=
    (continuous_markWeight ..).measurable.comp (paint_measurable m.rows m.stable 0)
  refine stationary_center m.rows.stationary.space hg (fun _ => markWeight_bound ..) ?_ ?_
  · intro i
    exact ((continuous_markWeight c n l).measurable.comp
      ((h.v i).prodMk (m.stable.measurable i))).sub (measurable_single m.law.measurable ..)
  filter_upwards [h.aligns,m.orbit,m.law.convergence] with x hx he hc i
  have hh : upper F.space.pos (markWeight c n l ∘ rootPaint P V) x =
      ∫ y, markWeight c n l y ∂lawMeasure η x :=
    (orbit_bounded hc.pos (singleTest c n l)).limsup_eq
  rw [hh,comp_apply,← he,rowTest,CrossingRow.point,hx.v]
  rfl

end Directions.BandGap.Lift.Passage
