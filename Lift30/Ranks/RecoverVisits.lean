module

public import Lift30.Ranks.RecoverPath

/-! # Proportional windows and the absence of adjacent drifts -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

variable {Ω : Type*} [MeasurableSpace Ω] {F : Flow Ω} {μ : Measure Ω}

def locations (F : Flow Ω) (z w ε : ℝ) (N : ℕ) (i : ℤ) : Set Ω :=
  {ω | |F.speed ω i-z| ≤ ε ∧ ∀ j : ℤ, N ≤ j.natAbs →
    |(F.rank ω j i:ℝ)-i-j*w| ≤ ε*|(j:ℝ)|}

theorem sites (hs : F.Stationary μ) (z w ε : ℝ) (N : ℕ) :
    Stationary μ (locations F z w ε N) := by
  constructor
  · intro i
    unfold locations
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (measurableSet_le (continuous_abs.measurable.comp
      ((hs.measurable_speed i).sub measurable_const)) measurable_const).inter ?_
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have hm := (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp (hs.ranks j i)
    exact measurableSet_le (continuous_abs.measurable.comp
      ((hm.sub measurable_const).sub measurable_const)) measurable_const
  intro k
  refine ⟨_,hs.space k,Eventually.of_forall ?_⟩
  intro ω i
  simp only [locations,Set.mem_ofPred,F.speed_spatial,F.spatial,add_comm i k,
    Int.cast_add,Int.cast_sub,sub_sub,add_assoc]

def firstAbove (v : ℤ → ℝ) (q : ℚ) (i : ℤ) :=
  (q:ℝ) < v i ∧ ∀ j : ℤ, (q:ℝ) < v j → v i ≤ v j

theorem upper_floor (hs : F.Stationary μ) (q : ℚ) :
    Stationary μ (fun i => {ω | firstAbove (F.speed ω) q i}) := by
  constructor
  · intro i
    unfold firstAbove
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (measurableSet_lt measurable_const (hs.measurable_speed i)).inter ?_
    exact MeasurableSet.iInter fun j =>
      (measurableSet_lt measurable_const (hs.measurable_speed j)).imp
        (measurableSet_le (hs.measurable_speed i) (hs.measurable_speed j))
  intro k
  refine ⟨_,hs.space k,Eventually.of_forall ?_⟩
  intro ω i
  simp only [Set.mem_ofPred,firstAbove,F.speed_spatial,add_comm k i]
  apply and_congr_right
  intro _
  constructor
  · exact fun h j => h (j+k)
  intro h j
  simpa only [sub_add_cancel] using h (j-k)

def Between (v : ℤ → ℝ) := ∀ ⦃i j⦄, v i < v j → ∃ l, v i < v l ∧ v l < v j

variable [IsFiniteMeasure μ]

theorem between (hs : F.Stationary μ) :
    ∀ᵐ ω ∂μ, Injective (F.speed ω) → Between (F.speed ω) := by
  have h := ae_all_iff.mpr fun q => (upper_floor hs q).unbounded
  filter_upwards [h] with ω hw hi i j hij
  obtain ⟨q,hq,hr⟩ := exists_rat_btwn hij
  by_contra! hn
  have hj : firstAbove (F.speed ω) q j := ⟨hr,fun l hl => hn l (hq.trans hl)⟩
  obtain ⟨k,hk,he⟩ := frequently_atTop.mp (hw q ⟨j,hj⟩) (j+1)
  have h₁ : firstAbove (F.speed ω) q k := he
  have hh := hi (le_antisymm (hj.2 _ h₁.1) (h₁.2 _ hj.1))
  omega

theorem windows (hs : F.Stationary μ) :
    ∀ᵐ ω ∂μ, ∀ d : Diagram, d.rank = F.rank ω → d.Drifts (F.speed ω) →
      Windows d (F.speed ω) (F.speed ω) := by
  have h := ae_all_iff.mpr fun z : ℚ => ae_all_iff.mpr fun w : ℚ =>
    ae_all_iff.mpr fun ε : ℚ => ae_all_iff.mpr fun N => (sites hs z w ε N).both
  filter_upwards [h] with ω hw d he hd
  apply RationalWindows.full _ hd
  intro z w ε N
  unfold Fills Site Accurate
  rw [he]
  exact hw z w ε N

end Directions.BandGap.Lift.Rank.Recover
