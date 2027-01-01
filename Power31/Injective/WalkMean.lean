/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ScoreEnd
public import Lift30.Flows.DriftAverage

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Walking

variable {L M : ℝ}

section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {P : Flow Ω} {f : Ω → ℝ}

def mean (P : Flow Ω) (f : Ω → ℝ) := upper P.space.pos f

structure Fixed (P : Flow Ω) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ 1
  follows : ∀ t x, f (P.follow.move t x) = f x

theorem Fixed.same (h : Fixed P f) (i : ℤ) (x : Ω) :
    mean P f (P.space.move i x) = mean P f x :=
  Axis.move_fixed (U:=P.space) (mean P f) (upper_invariant h.bound _) i x

theorem Fixed.follows_mean (h : Fixed P f) (t : ℤ) (x : Ω) :
    mean P f (P.follow.move t x) = mean P f (P.time.move t x) :=
  h.same _ _

theorem Fixed.shift (h : Fixed P f) (t i : ℤ) (x : Ω) :
    mean P f (P.follow.move t (P.space.move i x)) = mean P f (P.follow.move t x) := by
  rw [h.follows_mean,h.follows_mean,P.comm t i,h.same]

theorem Fixed.measurable (h : Fixed P f) (hp : P.Stationary ν) :
    Measurable (mean P f) :=
  measurable_upper (hp.space 1).measurable h.meas

variable [IsFiniteMeasure ν]

theorem Fixed.equal_int (h : Fixed P f) (hp : P.Stationary ν)
    {A : Set Ω} (hA : MeasurableSet A) (ha : ∀ x, P.space.pos x ∈ A ↔ x ∈ A) :
    (∫ x in A, mean P f x ∂ν) = ∫ x in A, f x ∂ν :=
  integral_upper_eq (restrict_invariant (hp.space 1) hA ha) h.meas h.bound

theorem Fixed.preserve (h : Fixed P f) (hp : P.Stationary ν) (t : ℤ) :
    ∀ᵐ x ∂ν, mean P f (P.follow.move t x) = mean P f x := by
  have hm := h.measurable hp
  have hf := hm.comp (hp.follow t).measurable
  have hb (x : Ω) : |mean P f x| ≤ 1 := abs_upper_le h.bound _ _
  have hi := integrable_of_bound (μ:=ν) hf (fun x => hb (P.follow.move t x))
  refine Rank.Flow.ae_eq_of_fixed_integrals hf hm hi (integrable_of_bound hm hb)
    (h.shift t 1) (h.same 1) ?_
  intro A hA ha
  let S := P.follow.move (-t) ⁻¹' A
  have hs : MeasurableSet S := (hp.follow (-t)).measurable hA
  have hs' : ∀ x, P.space.pos x ∈ S ↔ x ∈ S := by
    have hall : ∀ j x, P.space.move j x ∈ A ↔ x ∈ A := by
      intro j x
      exact Iff.of_eq (Axis.move_fixed (U:=P.space) (fun y => y ∈ A)
        (fun y => propext (ha y)) j x)
    have he (x : Ω) : x ∈ S ↔ P.time.move (-t) x ∈ A := hall _ _
    intro x
    rw [he,he,Axis.pos,P.comm (-t) 1,hall]
  have hr := (hp.follow (-t)).restrict_preimage hA
  have hx := Rank.Flow.integral_pull hr hf
  have hy := Rank.Flow.integral_pull hr h.meas
  simp only [comp_apply,← P.follow.add,add_neg_cancel,P.follow.zero,h.follows] at hx hy
  exact hx.symm.trans ((h.equal_int hp hs hs').trans (hy.trans (h.equal_int hp hA ha).symm))

theorem Fixed.all (h : Fixed P f) (hp : P.Stationary ν) :
    ∀ᵐ x ∂ν, ∀ t i, mean P f (P.root x t i) = mean P f x := by
  filter_upwards [ae_all_iff.mpr (h.preserve hp)] with x hx t i
  rw [Flow.root,h.same,←h.follows_mean]
  exact hx t

end

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
