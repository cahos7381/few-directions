/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawSquare

/-!
# Equivariance and stationarity of the square law
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable [Nonempty K] {Ω : Type*} {U V : Axis Ω} {f : Ω → K}

def Axis.Commutes (U V : Axis Ω) : Prop :=
  ∀ i j, Function.Commute (U.move i) (V.move j)

theorem Axis.Commutes.symm (h : U.Commutes V) : V.Commutes U :=
  fun i j => (h j i).symm

theorem Axis.commutes_self (U : Axis Ω) : U.Commutes U :=
  fun i j x => by rw [← U.add, ← U.add, add_comm]

theorem Axis.move_fixed {Y : Type*} (q : Ω → Y) (h : ∀ x, q (U.pos x) = q x)
    (j : ℤ) (x : Ω) : q (U.move j x) = q x := by
  have hp (n : ℕ) (y : Ω) : q (U.move n y) = q y := by
    induction n with
    | zero => rw [Nat.cast_zero, U.zero]
    | succ n ih => rw [Nat.cast_succ, add_comm, U.add, h, ih]
  rcases le_total 0 j with hj|hj
  · simpa [hj] using hp j.toNat x
  have he := hp (-j).toNat (U.move j x)
  rw [← U.add, show ((-j).toNat:ℤ) + j = 0 by omega, U.zero] at he
  exact he.symm

theorem upper_comp {T P : Ω → Ω} (h : Function.Commute T P) (g : Ω → ℝ)
    (x : Ω) : upper T g (P x) = upper T (g ∘ P) x := by
  unfold upper birkhoffAverage birkhoffSum
  refine congrArg (fun a : ℕ → ℝ => limsup a atTop) ?_
  funext n
  simp only [Function.comp_apply, fun k => h.iterate_left k x]

theorem square_move_first (U V : Axis Ω) (f : Ω → K) (j : ℤ) (x : Ω) :
    squareLaw U V f (U.move j x) = squareLaw U V f x := by
  apply Axis.move_fixed (U := U) (squareLaw U V f) _ j x
  intro y
  unfold squareLaw
  congr 1
  funext i
  exact upper_invariant
    (abs_upper_le (fun z => test_bound (denseSeq C(K, ℝ) i) (f z)) V.pos) U.pos y

theorem square_move_second (h : U.Commutes V) (f : Ω → K) (j : ℤ) (x : Ω) :
    squareLaw U V f (V.move j x) = squareLaw U V f x := by
  apply Axis.move_fixed (U := V) (squareLaw U V f) _ j x
  intro y
  unfold squareLaw
  congr 1
  funext i
  rw [upper_comp (h 1 1)]
  have he : (upper V.pos (denseSeq C(K, ℝ) i ∘ f)) ∘ V.pos =
      upper V.pos (denseSeq C(K, ℝ) i ∘ f) :=
    funext fun z => upper_invariant (fun w => test_bound (denseSeq C(K, ℝ) i) (f w)) V.pos z
  rw [he]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem square_equivariant (hU : U.Preserves μ) (hV : V.Preserves μ) (hf : Measurable f)
    {P : Ω → Ω} (hP : MeasurePreserving P μ μ)
    (hu : ∀ i, Function.Commute (U.move i) P) (hv : ∀ i, Function.Commute (V.move i) P)
    (p : C(K, K)) (he : ∀ ω, p (f ω) = f (P ω)) :
    ∀ᵐ ω ∂μ, (squareLaw U V f ω : Measure K).map p =
      (squareLaw U V f (P ω) : Measure K) := by
  have hs := square_empirical hU hV hf
  filter_upwards [hs, hP.quasiMeasurePreserving.ae hs] with ω h₁ h₂
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map_of_stronglyMeasurable p.continuous.measurable g.continuous.stronglyMeasurable]
  refine tendsto_nhds_unique (h₁ (g.toContinuousMap.comp p)) ((h₂ g.toContinuousMap).congr' ?_)
  filter_upwards with n
  simp only [Axis.avg, ContinuousMap.comp_apply, Function.comp_apply, he, fun j => hu j ω,
    fun i j => hv i (U.move j ω)]

theorem square_preserves (hU : U.Preserves μ) (hV : V.Preserves μ) (hf : Measurable f)
    (hc : U.Commutes V) (U' V' : Axis K)
    (cu : ∀ i, Continuous (U'.move i)) (cv : ∀ i, Continuous (V'.move i))
    (eu : ∀ i x, U'.move i (f x) = f (U.move i x))
    (ev : ∀ i x, V'.move i (f x) = f (V.move i x)) :
    ∀ᵐ ω ∂μ, U'.Preserves (squareLaw U V f ω : Measure K) ∧
      V'.Preserves (squareLaw U V f ω : Measure K) := by
  have hu (i : ℤ) := square_equivariant hU hV hf (hU i)
    (fun j => U.commutes_self j i) (fun j => hc.symm j i) ⟨_, cu i⟩ (eu i)
  have hv (i : ℤ) := square_equivariant hU hV hf (hV i)
    (fun j => hc j i) (fun j => V.commutes_self j i) ⟨_, cv i⟩ (ev i)
  filter_upwards [ae_all_iff.mpr hu, ae_all_iff.mpr hv] with ω ha hb
  exact ⟨fun i => ⟨(cu i).measurable, (ha i).trans (by rw [square_move_first])⟩,
    fun i => ⟨(cv i).measurable, (hb i).trans (by rw [square_move_second hc])⟩⟩

end Directions.BandGap.Lift.Average
