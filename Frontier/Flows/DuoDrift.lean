/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseUniform

/-!
# Uniform long-time drift on a large fraction of each rank window
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable {P : Flow Ω} {ω : Ω} {N T k : ℕ} {i t : ℤ}

def deviants (P : Flow Ω) (k N : ℕ) (i : ℤ) : Set Ω :=
  {ω | ∃ t : ℤ, N ≤ t.natAbs ∧ (1:ℝ)/(k+1) ≤
    |(P.rank (P.space.move i ω) t 0 : ℝ)/t-P.speed (P.space.move i ω) 0|}

def Settled (P : Flow Ω) (ω : Ω) : Prop := ∀ k : ℕ, Rank.Thin (P.deviants k) ω

section
variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.deviants (ht : P.Stationary μ) (k N : ℕ) :
    Rank.Stationary μ (P.deviants k N) := by
  constructor
  · intro i
    simp only [Flow.deviants,Set.ofPred_and,Set.ofPred_exists]
    refine .iUnion fun t => (MeasurableSet.const _).inter ?_
    apply measurableSet_le measurable_const
    simp only [← Real.norm_eq_abs]
    apply Measurable.norm
    apply Measurable.sub
    · exact ((measurable_of_countable (fun i : ℤ => (i:ℝ))).comp
        ((ht.ranks t 0).comp (ht.space i).measurable)).div_const _
    exact (ht.measurable_speed 0).comp (ht.space i).measurable
  intro j
  refine ⟨_,ht.space j,Eventually.of_forall fun ω i => ?_⟩
  simp only [Flow.deviants,Set.mem_ofPred_eq,←P.space.add,add_comm j i]

variable [IsFiniteMeasure μ]

theorem Stationary.settled (ht : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, P.Settled ω := by
  unfold Settled
  apply ae_all_iff.mpr
  intro k
  have hm : Antitone fun N => P.deviants k N 0 := by
    rintro m n h ω ⟨t,hr,hh⟩
    exact ⟨t,h.trans hr,hh⟩
  apply Rank.thin_ae (ht.deviants k) hm
  filter_upwards [ht.drifts hi] with ω hd
  have he := Metric.tendsto_nhds.mp (hd 0) ((1:ℝ)/(k+1)) (by positivity)
  simp only [Real.dist_eq] at he
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp he).image Int.natAbs).bddAbove
  filter_upwards [eventually_gt_atTop M] with N hN hn
  obtain ⟨t,ht,hh⟩ := hn
  rw [P.space.zero] at hh
  exact (hN.trans_le ht).not_ge (hM ⟨t,not_lt.mpr hh,rfl⟩)

end

theorem Settled.window (hs : P.Settled ω) (C q k : ℕ) :
    ∃ N : ℕ, ∀ᶠ T : ℕ in atTop, ∃ I ⊆ Tail.axis ((C+1)*T),
      q*(Tail.axis ((C+1)*T) \ I).card < T ∧ ∀ i ∈ I, ∀ t : ℤ, N ≤ t.natAbs →
      |((P.rank ω t i:ℝ)-i)/t-P.speed ω i| < (1:ℝ)/(k+1) := by
  obtain ⟨N,hN⟩ := hs k ((C+1)*q)
  have ht : Tendsto (fun T : ℕ => (C+1)*T) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro T
    simp only [id_eq,add_mul,one_mul]
    omega
  refine ⟨N,?_⟩
  filter_upwards [ht.eventually hN] with T hh
  let Y := Rank.badSet (P.deviants k N) ω ((C+1)*T)
  let X := Tail.axis ((C+1)*T)
  refine ⟨X \ Y,sdiff_subset,?_,?_⟩
  · apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card
      (show X \ (X \ Y) ⊆ Y by
        intro i hi
        exact of_not_not fun h => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩))))
    apply Nat.lt_of_mul_lt_mul_left (a:=C+1)
    rw [←mul_assoc]
    exact hh
  intro i hi t ht
  obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
  by_contra! hn
  exact hb (mem_filter.mpr ⟨hi,t,ht,by
    rw [P.spatial,P.speed_spatial,zero_add,Int.cast_sub]
    exact hn⟩)

end Flow

end Directions.BandGap.Lift.Rank.Wild
