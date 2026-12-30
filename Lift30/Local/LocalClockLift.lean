/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalAffineAxis
public import Lift30.Local.LocalCover
public import Lift30.Local.LocalSpaceLift
public import Lift30.Local.LocalRestriction

/-!
# A second finite center from failure of clock escape
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average

attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω E : Type} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E] [ProperSpace E]
    [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Flow Ω}
    {S : Ω → ℤ → E} {a b : Ω → E}

omit [MeasurableSpace E] [ProperSpace E] [BorelSpace E] in
theorem chartShift_finite (a b : E) (z : OnePoint E) :
    chartShift a b z ≠ OnePoint.infty ↔ z ≠ OnePoint.infty := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    rw [chartShift,pointAffine,OnePoint.map_some]
    exact iff_of_true (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm

omit [MeasurableSpace E] [ProperSpace E] [BorelSpace E] in
theorem chartShift_center {a : E} (ha : a ≠ 0) (b : E) {z : OnePoint E}
    (hz : z ≠ OnePoint.infty) :
    unpoint z - b = a*unpoint (chartShift a b z) := by
  obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hz
  rw [chartShift,pointAffine,OnePoint.map_some,unpoint_some,unpoint_some]
  field_simp
  ring

theorem stationary_center (hs : F.Stationary μ) (hm : ∀ i, Measurable (fun ω => S ω i))
    (ha : Measurable a) (hb : Measurable b) (hne : ∀ ω, a ω ≠ 0)
    (hr : ∀ k ω, a (F.space.move k ω) = a ω ∧ b (F.space.move k ω) = b ω)
    (he : ∀ᵐ ω ∂μ, b ω = S ω 1 ∧ ∀ j, S ω (1+j)-S ω 1 = a ω*S (F.time.pos ω) j)
    (hx : ¬ClockMeanEscape μ S) :
    ∃ (G : Flow (Ω × OnePoint E)) (ν : ProbabilityMeasure (Ω × OnePoint E))
        (c : Ω × OnePoint E → E),
      LocalCover F G μ (ν : Measure (Ω × OnePoint E)) ∧ Measurable c ∧
      (∀ k, ∀ᵐ p ∂(ν : Measure (Ω × OnePoint E)), c (G.space.move k p) = c p) ∧
      ∀ᵐ p ∂(ν : Measure (Ω × OnePoint E)), ∃ x : E, x ≠ 0 ∧
        c p-S p.1 1 = x*c (G.time.pos p) ∧
        ∀ j, S p.1 (1+j)-S p.1 1 = x*S (G.time.pos p).1 j := by
  have hf : ¬∀ q : ℝ, FiberNull μ F.time.pos F.space.pos
      (fun ω => chartShift (a ω) (b ω)) (finiteClock E q) := by
    intro h
    apply hx
    intro q
    refine FiberNull.affine_mean hs.time (hs.space 1) (F.comm 1 1).symm ha hb hne
      (Eventually.of_forall (hr 1)) hm ?_ (h q)
    intro i
    filter_upwards [he] with ω hω
    rw [hω.1,← hω.2,show 1+(i-1) = i by omega,sub_add_cancel]
  obtain ⟨q,hq⟩ := not_forall.mp hf
  unfold FiberNull at hq
  push Not at hq
  obtain ⟨ν,hπ,ht,hr',hν⟩ := hq
  let A := {p : Ω × OnePoint E | p.2 ≠ OnePoint.infty}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun measurable_snd (measurable_const (a := OnePoint.infty))).compl
  let ρ := (ν : Measure (Ω × OnePoint E))
  have hρ : ρ A ≠ 0 := by
    intro hz
    apply hν
    refine measure_mono_null ?_ hz
    intro p h
    obtain ⟨x,_,heq⟩ := h
    exact OnePoint.ne_infty_iff_exists.mpr ⟨x,heq⟩
  let η := onEvent ρ A
  have hη : IsProbabilityMeasure η := onEvent_probability hρ
  let T := affineAxis F.time hne b
  let R := spaceLift F (OnePoint E)
  have hT : T.Preserves η := by
    refine affineAxis_preserving (hs.time (-1)).measurable ha hb hne
      (onEvent_preserving ht hA ?_)
    exact Eventually.of_forall fun p => chartShift_finite _ _ _
  have hR : R.Preserves η := by
    apply axis_preserving_pos
    · exact onEvent_preserving hr' hA (Eventually.of_forall fun _ => Iff.rfl)
    exact ((hs.space (-1)).measurable.comp measurable_fst).prodMk measurable_snd
  have hc : T.Commutes R := by
    apply axis_commutes_pos
    rw [show T.pos = affineStep F.time a b from affineAxis_pos _ _ _]
    intro p
    refine Prod.ext (F.comm 1 1 p.1) ?_
    change chartShift (a (F.space.pos p.1)) (b (F.space.pos p.1)) p.2 =
      chartShift (a p.1) (b p.1) p.2
    rw [Axis.pos,(hr _ _).1,(hr _ _).2]
  let G := rankExtension F T R hc (affineAxis_fst F.time hne b) (fun _ _ => rfl)
  have hg : RankCover F G := ⟨affineAxis_fst F.time hne b,fun _ _ => rfl,fun _ => rfl⟩
  have hπ' := hπ.quasiMeasurePreserving.mono_left (onEvent_ac ρ A)
  refine ⟨G,⟨η,hη⟩,fun p => unpoint p.2,hg.cover hs hπ' hT hR,
    measurable_unpoint.comp measurable_snd,fun _ => Eventually.of_forall fun _ => rfl,?_⟩
  filter_upwards [hπ'.ae he,onEvent_mem ρ hA] with p hω hfinite
  refine ⟨a p.1,hne _,?_,?_⟩
  · rw [← hω.1,show G.time.pos = affineStep F.time a b from affineAxis_pos F.time hne b]
    exact chartShift_center (hne p.1) (b p.1) hfinite
  rw [Axis.pos,hg.time]
  exact hω.2

end Directions.BandGap.Lift

