module

public import Directions.Margin.Turn28Measure

/-!
# Covariance of weak limits and disk estimates
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.Turn28

open BandGap BandGap.Sift Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {P : Finset ℂ} {p u : ℂ} {C α : ℝ} {φ : ℕ → ℕ}


theorem empirical_limit (hu : ‖u‖ = 1) (hl : EmpiricalLimit Q μ) :
    EmpiricalLimit (push u ∘ Q) (spin u μ) := by
  intro f hf
  rw [spin,integral_map (measurable u).aemeasurable hf.aestronglyMeasurable]
  refine (hl (fun x => f (u*x)) (by fun_prop)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [empirical, empirical, card hu, push, sum_image (injective hu).injOn]

theorem average (hu : ‖u‖ = 1) (n : ℕ) (P : Finset ℂ) (f : ℂ → ℝ) :
    Frost.average n (push u P) f = Frost.average n P (fun x => f (u*x)) := by
  rw [Frost.average,Frost.average,push,sum_image (injective hu).injOn]

theorem directions (hu : ‖u‖ = 1) (hl : DirectionLimit Q Λ) :
    DirectionLimit (push u ∘ Q) (spin (u^2) Λ) := by
  intro f hf
  rw [spin,integral_map (measurable _).aemeasurable hf.aestronglyMeasurable]
  refine (hl (fun x => f (u^2*x)) (by fun_prop)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [card hu,codes_push hu,average (unit_sq hu)]

theorem size (hu : ‖u‖ = 1) (hs : Tendsto (fun i => (Q i).card) atTop atTop) :
    Tendsto (fun i => ((push u ∘ Q) i).card) atTop atTop :=
  hs.congr' (Eventually.of_forall fun i => (card hu (Q i)).symm)

theorem counts (hu : ‖u‖ = 1) (hc : Frost.Counts atTop Q C α) :
    Frost.Counts atTop (push u ∘ Q) C α := by
  constructor
  · intro z t ht
    obtain ⟨x,rfl⟩ := (multiplyBy u (ne_zero hu)).surjective z
    filter_upwards [hc.fixed x t ht] with i hi
    dsimp only [Function.comp_apply]
    rw [multiplyBy_apply,card hu,push,Finset.filter_image,card_image_of_injective _ (injective hu)]
    simpa only [← mul_sub,norm hu] using hi
  · intro ε he
    obtain ⟨R,hR,hh⟩ := hc.logs ε he
    refine ⟨R,hR,?_⟩
    filter_upwards [hh] with i hi
    intro z hz r hr hr'
    dsimp only [Function.comp_apply] at hz ⊢
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [card hu,push,← image_erase (injective hu),sum_image (injective hu).injOn]
    simpa only [← mul_sub,norm hu] using hi x hx r hr hr'

theorem cloud (hu : ‖u‖ = 1) (hc : Frost.Cloud atTop Q Q μ C α B) :
    Frost.Cloud atTop (push u ∘ Q) (push u ∘ Q) (spin u μ) C α B := by
  refine ⟨hc.pos,hc.exponent,size hu hc.size,Eventually.of_forall (fun _ => Finset.Subset.refl _),
    counts hu hc.count,hc.bound.mono (fun _ h => bounded hu h),?_,?_⟩
  · apply (ae_map_iff (measurable u).aemeasurable (measurableSet_le (by fun_prop)
      measurable_const)).mpr
    exact hc.compact.mono fun p hp => (norm hu p).trans_le hp
  intro f hf
  rw [spin,integral_map (measurable u).aemeasurable hf.aestronglyMeasurable]
  refine (hc.weak (fun x => f (u*x)) (by fun_prop)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [card hu,average hu]

end Directions.Turn28
