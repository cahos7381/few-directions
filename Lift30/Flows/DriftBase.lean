/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DriftMarks
public import Lift30.Flows.DriftCentered
public import Lift30.Flows.RowOrbit

/-!
# Velocity, activity and the two-sided diffuse velocity law on the continuous extension
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Drawing

open Paths Average
open _root_.Lift30 (blockMean)
open _root_.Lift30.Second (Base)
open _root_.Lift30.Row (RowLaw)

variable {B : ℝ} {μ : Measure (State B)} {F : State B → Profile}

theorem activity_shift (x : State B) (j a t : ℤ) :
    (readout B).activity (shift (j,a) (decorate x)) t =
      (readout B).activity (decorate x) (j+t) := by
  rw [← decorate_root,activity_decorate,activity_decorate,busy_root]

theorem velocity_shift (x : State B) (j a i : ℤ) :
    (readout B).velocity (shift (j,a) (decorate x))
        ((flow (Decor B)).rank (decorate x) j i-a) =
      (readout B).velocity (decorate x) i := by
  rw [← decorate_root,rank_decorate,velocity_decorate,velocity_decorate,Flow.speed_root]

theorem LimitRows.speed (h : LimitRows μ F) :
    ∀ᵐ x ∂μ, (F x).V = (readout B).velocity (decorate x) := by
  filter_upwards [h.represents.agrees] with x hx
  funext i
  rw [Profile.V,hx.2.2.2,velocity_decorate]

theorem LimitRows.measured_time (h : LimitRows μ F) (j : ℤ) :
    Measurable (fun y : Decorated B => (F (restore y)).T j) :=
  (h.represents.source.ratios.clock j).comp measurable_restore

theorem LimitRows.plots_decorated (h : LimitRows μ F) :
    ∃ J, ∀ᵐ x ∂μ, (flow (Decor B)).FinitePlots (decorate x) J := by
  obtain ⟨J,hp⟩ := h.plots
  refine ⟨J,?_⟩
  filter_upwards [hp] with x hx n
  obtain ⟨Q,D,hp⟩ := hx n
  exact ⟨Q,D,hp.injective,hp.general,fun ht hi hk hs =>
    hp.reads ht hi hk ((swap_decorate _ _ _ _).mp hs)⟩

variable [IsFiniteMeasure μ]

theorem LimitRows.base (h : LimitRows μ F) :
    ∀ᵐ x ∂μ, Base (readout B) (decorate x) := by
  filter_upwards [h.represents.speed_injective,h.stationary.mean_zero h.paired] with x hi hz
  refine ⟨?_,?_,?_,?_,velocity_shift x,activity_shift x,?_⟩
  · intro i k he
    rw [velocity_decorate,velocity_decorate] at he
    exact hi (neg_injective he)
  · intro i
    rw [velocity_decorate,abs_neg]
    exact (system B).speed_bound _ _
  · intro j
    rw [activity_decorate]
    split <;> simp
  · intro j
    simp only [activity_decorate,_root_.Lift30.Second.swap,swap_decorate]
    change (if busy x j then (1:ℝ) else 0) = 1 ↔ busy x j
    by_cases h' : busy x j <;> simp [h']
  simpa only [blockMean,zero_add,velocity_decorate] using hz

theorem LimitRows.tick (h : LimitRows μ F) (j : ℤ) :
    ∀ᵐ x ∂μ, ∀ i, (F (restore (shift (j,0) (decorate x)))).T i =
      (F x).T (j+i) - (F x).T j := by
  filter_upwards [h.represents.motion h.stationary j 0] with x hx i
  rw [← decorate_root,restore_decorate _]
  exact hx.1 i

theorem LimitRows.law (h : LimitRows μ F) :
    ∀ᵐ x ∂μ, ∃ ν : ProbabilityMeasure (Set.Icc (-1:ℝ) 1),
      NullSingletonClass (ν : Measure (Set.Icc (-1:ℝ) 1)) ∧
      RowLaw (fun i : ℤ => ((decorate x).2 (0,i)).1) (ν : Measure (Set.Icc (-1:ℝ) 1)) := by
  let K := Set.Icc (-1:ℝ) 1
  let : Nonempty K := ⟨⟨0,by simp [K]⟩⟩
  let f : State B → K := fun x => (decor B x).1
  let U := (system B).space
  have ht : MeasurePreserving U.pos μ μ := h.stationary.space 1
  have hs : MeasurePreserving U.neg μ μ := h.stationary.space (-1)
  have hf : Measurable f := (measurable_decor h.stationary).fst
  have he (x : State B) (i : ℤ) : ((decorate x).2 (0,i)).1 = f (U.move i x) := by
    change f ((system B).root x 0 i) = _
    rw [Flow.root,Axis.zero]
  have hd : ∀ᵐ x ∂μ, Injective (fun n : ℕ => f (U.pos^[n] x)) := by
    filter_upwards [h.base] with x hx i j hij
    change f (U.pos^[i] x) = f (U.pos^[j] x) at hij
    rw [← U.nat_move,← U.nat_move,← he,← he] at hij
    exact Int.ofNat_injective (hx.speeds (congrArg Subtype.val hij))
  filter_upwards [Average.empirical ht hf,empirical_reverse ht hs U.inverse U.inverse' hf,
    Average.law_diffuse ht hf hd] with x hp hm hn
  refine ⟨_,hn,RowLaw.of_birkhoff hp hm ?_ ?_⟩
  · intro i
    rw [← U.nat_move,he]
  intro i
  rw [← U.neg_move,he]

end Directions.BandGap.Lift.Rank.Drawing
