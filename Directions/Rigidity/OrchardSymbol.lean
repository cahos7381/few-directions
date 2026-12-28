module

public import Directions.Rigidity.OrchardLinear

/-!
# Identifying the continuum score and the derivative of the signed field
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}

open Plex Frost Canopy Fekete
variable [IsFiniteMeasure μ]

def sheet (μ Λ : Measure ℂ) (A D : ℂ → ℝ) (F : ℂ → ℂ) (v : ℂ) :=
  Bearing.signedField (partMeasure μ D) (partMeasure μ A) Λ (fun z => (F z).re) v

theorem surface (hp : PointLaw μ B) (hv : v.im≠0)
    (ha : Fraction μ A) (hd : Fraction μ D) (hF : Continuous F) :
    Surface μ (logDistance (project v)) A D (externalAt F v) := by
  refine ⟨hp.nonreal_log hv,fun x y => ?_,ha,hd,?_⟩
  · rw [logDistance,logDistance,norm_sub_rev]
  exact continuous_integrable hp.bounded (continuous_re.comp (hF.comp (chart_continuous _)))

theorem negative (hp : PointLaw μ B) (hv : v.im≠0) :
    CondNegative μ (logDistance (project v)) := by
  refine logDistance_negative (chart_continuous v).measurable (hp.nonreal hv) ?_
    (hp.nonreal_log hv)
  apply continuous_integrable hp.bounded
  unfold sphereGauge
  exact (continuous_const.add ((chart_continuous v).norm.pow 2)).log (fun x => (show 0<1+‖project v x‖^2 by positivity).ne')

omit [IsFiniteMeasure μ] in
theorem part_potential (hf : Fraction μ f) (v x : ℂ) :
    U (partMeasure μ f) v x = potential μ (logDistance (project v)) f x :=
  hf.part_integral (fun y => Real.log (gap v x y))

omit [IsFiniteMeasure μ] in
theorem sheet_variation (ha : Fraction μ A) (hd : Fraction μ D)
    (hf : Fraction μ f) (v x : ℂ) (k : ℝ) :
    sheet μ Λ A D F v x + k * U (partMeasure μ f) v x =
      Bearing.potential Λ v + variation μ (logDistance (project v)) A D
        (externalAt F v) f k x := by
  rw [sheet,Bearing.signedField,part_potential ha,part_potential hd,part_potential hf,
    variation,externalAt]
  ring

omit [IsFiniteMeasure μ] in
theorem sheet_barrier (ha : Fraction μ A) (hd : Fraction μ D)
    (hf : Fraction μ f) (v x : ℂ) :
    barrier (partMeasure μ f) v (sheet μ Λ A D F v) x =
      -(Bearing.potential Λ v + variation μ (logDistance (project v)) A D
        (externalAt F v) f 2 x) :=
  congrArg Neg.neg (sheet_variation ha hd hf v x 2)

theorem ordered_best (hp : PointLaw μ B) (hv : v.im≠0)
    (ha : Fraction μ A) (hd : Fraction μ D) (hF : Continuous F) (hf : Capped μ A b f)
    (ho : Ordered (partMeasure μ A) (partMeasure μ f) v (sheet μ Λ A D F v) c) :
    projectedScore μ A D F v f = bestChart μ A D b F v := by
  refine supports_best (surface hp hv ha hd hF) hf (negative hp hv)
    (c:=-c-Bearing.potential Λ v) ?_ ?_
  · intro x hx
    have hh := ho.1 x hx
    rw [sheet_barrier ha hd hf.fraction] at hh
    linarith only [hh]
  intro x hx
  have hh := ho.2 x hx
  rw [sheet_barrier ha hd hf.fraction] at hh
  linarith only [hh]

end Orchard

end Directions
