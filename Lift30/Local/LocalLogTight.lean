/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalAffineAxis
public import Lift30.Flows.LawProperAxes
public import Lift30.Local.LocalAxisTails

/-!
# An additive recurrence gives tightness on a positive part

No ergodicity, integrability or pointwise recurrence theorem for
infinite measures is used. A compact extension keeps a positive
probability of a finite initial point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Average Directions.LatticeGap
attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω : Type*} [MeasurableSpace Ω]
    {T : Axis Ω} {μ : Measure Ω} {ν : Measure (Ω × OnePoint ℝ)} {A : Ω → ℤ → ℝ}

def logStep (A : Ω → ℤ → ℝ) (ω : Ω) := A ω 1-A ω 0

def logAxis (T : Axis Ω) (A : Ω → ℤ → ℝ) :=
  affineAxis T (a := fun _ => (1:ℝ)) (fun _ => one_ne_zero) (logStep A)

theorem logAxis_move (hp : MeasurePreserving Prod.fst ν μ)
    (hu : (logAxis T A).Preserves ν)
    (he : ∀ᵐ ω ∂μ, ∀ j, A ω (1+j)-A ω 1 = A (T.pos ω) j-A (T.pos ω) 0) :
    ∀ᵐ p ∂ν, ∀ j, ((logAxis T A).move j p).2 =
      pointAffine 1 (-(A p.1 j-A p.1 0)) p.2 := by
  apply axis_ae_propagate hu
  · refine ae_of_all _ fun p => ?_
    rw [Axis.zero]
    rcases p with ⟨ω,z⟩
    induction z using OnePoint.rec <;> simp [pointAffine]
  intro j
  filter_upwards [hp.quasiMeasurePreserving.ae he] with p hω
  rw [add_comm j 1,Axis.add (logAxis T A) 1 j]
  have hcomm := (logAxis T A).commutes_self j 1 p
  rw [← hcomm]
  suffices hh : pointAffine 1
      (-(A ((logAxis T A).pos p).1 j-A ((logAxis T A).pos p).1 0))
      ((logAxis T A).pos p).2 = pointAffine 1 (-(A p.1 (1+j)-A p.1 0)) p.2 by
    rw [hh]
  rw [logAxis,affineAxis_pos]
  change pointAffine 1 (-(A (T.pos p.1) j-A (T.pos p.1) 0))
    (chartShift 1 (logStep A p.1) p.2) = _
  rw [← hω j]
  rcases p with ⟨ω,z⟩
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [pointAffine,chartShift,OnePoint.map_some,OnePoint.some_eq_iff,logStep]
    ring

theorem logAxis_tight [IsFiniteMeasure ν] (hp : MeasurePreserving Prod.fst ν μ)
    (hu : (logAxis T A).Preserves ν)
    (he : ∀ᵐ ω ∂μ, ∀ j, A ω (1+j)-A ω 1 = A (T.pos ω) j-A (T.pos ω) 0) :
    ∀ᵐ p ∂ν, p.2 ≠ OnePoint.infty → AxisTail (fun i => |A p.1 i|) := by
  let f (p : Ω × OnePoint ℝ) := unpoint p.2
  have hf : Measurable f := measurable_unpoint.comp measurable_snd
  obtain ⟨η,hη⟩ := spatial_law hu hf
  filter_upwards [logAxis_move hp hu he,hη.convergence] with p hm hn hfin
  let v (i : ℤ) := f ((logAxis T A).move i p)
  have hv := hn.centered (v := v) (fun _ => rfl)
  let g (y : ℝ) := |unpoint p.2+A p.1 0-y|
  have hg : Continuous g := (continuous_const.sub continuous_id).abs
  have hi (i : ℤ) : g (v i) = |A p.1 i| := by
    unfold v f g
    rw [hm,← point_unpoint hfin,pointAffine,OnePoint.map_some,unpoint_some,unpoint_some]
    congr 1
    ring
  have hh := AxisTail.of_tight (tight_of_rankLaw hv hg)
  simpa only [hi] using hh

theorem additive_tight_exists [IsProbabilityMeasure μ] (hT : T.Preserves μ)
    (hm : ∀ j, Measurable (fun ω => A ω j))
    (he : ∀ᵐ ω ∂μ, ∀ j, A ω (1+j)-A ω 1 = A (T.pos ω) j-A (T.pos ω) 0)
    {q : ℝ} (hr : ¬ Tendsto (fun n => axisMean 1 n
      (fun j => μ.real {ω | |A ω j-A ω 0| ≤ q})) atTop (𝓝 0)) :
    ¬ ∀ᵐ ω ∂μ, ¬ AxisTail (fun i => |A ω i|) := by
  intro hbad
  let S (ω : Ω) (i : ℤ) := A ω i-A ω 0
  have hs (i : ℤ) : Measurable (fun ω => S ω i) := (hm i).sub (hm 0)
  have hstep (i : ℤ) : ∀ᵐ ω ∂μ, S ω i = 1*S (T.pos ω) (i-1)+logStep A ω := by
    filter_upwards [he] with ω hω
    have hh := hω (i-1)
    rw [show 1+(i-1) = i by omega] at hh
    unfold S logStep
    rw [one_mul,← hh]
    ring
  apply hr
  simp only [← Real.norm_eq_abs]
  apply FiberNull.affine_mean (a := fun _ => (1:ℝ)) hT (MeasurePreserving.id _)
    (fun _ => rfl) measurable_const ((hm 1).sub (hm 0)) (fun _ => one_ne_zero)
    (ae_of_all _ (fun _ => ⟨rfl,rfl⟩)) hs hstep
  intro ν hp hu _
  have hU : (logAxis T A).Preserves (ν : Measure (Ω × OnePoint ℝ)) :=
    affineAxis_preserving (hT (-1)).measurable measurable_const ((hm 1).sub (hm 0))
      (fun _ => one_ne_zero) hu
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [logAxis_tight hp hU he,hp.quasiMeasurePreserving.ae hbad] with p h hb hp'
  exact hb (h (fun h' => OnePoint.infty_notMem_image_coe (h' ▸
    (show p.2 ∈ finiteClock ℝ q from hp'))))

end Directions.BandGap.Lift
