/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailSquare
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# High averages of a stationary field of events
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Window → Set Ω}

def hits (E : Window → Set Ω) (S : Finset Window) (ω : Ω) : ℕ :=
  (S.filter fun w => ω ∈ E w).card

def high (E : Window → Set Ω) (q R : ℕ) (p : Window) : Set Ω :=
  {ω | ∃ s ≤ R, (2*s+1)^2 ≤ q*hits E (square p s) ω}

omit [MeasurableSpace Ω] in
theorem hits_eq (E : Window → Set Ω) (S : Finset Window) (ω : Ω) :
    (hits E S ω : ℝ) = ∑ w ∈ S, (E w).indicator (1 : Ω → ℝ) ω := by
  rw [hits,boole_nat]
  simp [Set.indicator]

theorem measurable_high (he : ∀ p, MeasurableSet (E p)) (q R : ℕ) (p : Window) :
    MeasurableSet (high E q R p) := by
  have hs : high E q R p =
      ⋃ s : ℕ, ⋃ _ : s ≤ R, {ω | ((2*s+1)^2 : ℝ) ≤ (q:ℝ)*hits E (square p s) ω} := by
    ext ω
    simp only [high,Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
    apply exists_congr
    intro s
    exact and_congr_right fun _ => by norm_cast
  rw [hs]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (measurable_const.mul ?_)
  simp_rw [hits_eq]
  exact Finset.measurable_sum _ fun w _ => measurable_const.indicator (he w)

omit [MeasurableSpace Ω] in
theorem high_finite (E : Window → Set Ω) (q R : ℕ) (ω : Ω) :
    hits (high E q R) (box R) ω ≤ 4*q*hits E (box (2*R)) ω := by
  let A := (box R).filter fun w => ω ∈ high E q R w
  let D := (box (2*R)).filter fun w => ω ∈ E w
  have he : ∀ p, ∃ s, p ∈ A → s ≤ R ∧ (2*s+1)^2 ≤ q*hits E (square p s) ω := by
    intro p
    by_cases hp : p ∈ A
    · obtain ⟨s,hs,hh⟩ := (mem_filter.mp hp).2
      exact ⟨s,fun _ => ⟨hs,hh⟩⟩
    exact ⟨0,fun h => False.elim (hp h)⟩
  choose s hs using he
  apply packing A D s
  intro p hp
  obtain ⟨ht,hh⟩ := hs p hp
  apply hh.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨hw,hwe⟩ := mem_filter.mp hw
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨square_big (mem_filter.mp hp).1 ht hw,hwe⟩,hw⟩

structure Stationary (μ : Measure Ω) (E : Window → Set Ω) : Prop where
  sets : ∀ p, MeasurableSet (E p)
  move : ∀ p, ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
    ∀ᵐ ω ∂μ, ∀ w, ω ∈ E (p+w) ↔ f ω ∈ E w

theorem Stationary.eq (h : Stationary μ E) (p : Window) :
    μ.real (E p) = μ.real (E 0) := by
  obtain ⟨f,hf,hm⟩ := h.move p
  have he : E p =ᵐ[μ] f ⁻¹' E 0 := by
    filter_upwards [hm] with ω hw
    simpa only [add_zero,Set.mem_preimage] using hw 0
  exact congrArg ENNReal.toReal ((measure_congr he).trans (hf.measure_preimage (h.sets 0).nullMeasurableSet))

theorem Stationary.high (h : Stationary μ E) (q R : ℕ) :
    Stationary μ (high E q R) := by
  refine ⟨measurable_high h.sets q R,fun p => ?_⟩
  obtain ⟨f,hf,hm⟩ := h.move p
  refine ⟨f,hf,?_⟩
  filter_upwards [hm] with ω hw w
  apply exists_congr
  intro s
  have he : hits E (square (p+w) s) ω = hits E (square w s) (f ω) := by
    have hu : square (p+w) s = (square w s).image (p+·) := by
      simp only [square,image_image,Function.comp_def,add_assoc]
    rw [hu,hits,filter_image,card_image_of_injective _ (add_right_injective p)]
    simp only [hw,hits]
  rw [he]

end Directions.BandGap.Lift.Tail
