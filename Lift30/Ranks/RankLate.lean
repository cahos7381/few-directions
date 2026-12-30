/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankSparse

/-!
# Rare delays for tests on stationary increments and a shared clock
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U τ : Ω → ℤ → ℝ}

structure SpaceLaw (μ : Measure Ω) (U τ : Ω → ℤ → ℝ) : Prop where
  positions : ∀ i, Measurable fun ω => U ω i
  times : ∀ j, Measurable fun ω => τ ω j
  move : ∀ k, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, τ (T ω) = τ ω ∧
      ∀ i j, U (T ω) i-U (T ω) j = U ω (k+i)-U ω (k+j)

theorem SpaceLaw.gaps (h : SpaceLaw μ U τ) : GapLaw μ U := by
  intro ε
  refine ⟨fun i => measurableSet_lt measurable_const
    ((h.positions _).sub (h.positions _)),?_⟩
  intro k
  obtain ⟨T,ht,hs⟩ := h.move k
  refine ⟨T,ht,?_⟩
  filter_upwards [hs] with ω hw i
  simp only [hw.2,add_assoc]

def late (P : ℕ → Ω → ℤ → Prop) (N : ℕ) (i : ℤ) : Set Ω :=
  {ω | ¬P N ω i ∧ ∃ M, P M ω i}

theorem late_thin [IsFiniteMeasure μ] (h : SpaceLaw μ U τ)
    {P : ℕ → Ω → ℤ → Prop}
    (hm : ∀ N i, MeasurableSet {ω | P N ω i})
    (hp : ∀ ⦃M N : ℕ⦄, M ≤ N → ∀ ω i, P M ω i → P N ω i)
    (hs : ∀ (k : ℤ) (ω ω' : Ω), τ ω' = τ ω →
      (∀ i j, U ω' i-U ω' j = U ω (k+i)-U ω (k+j)) →
      ∀ N i, P N ω (k+i) ↔ P N ω' i) :
    ∀ᵐ ω ∂μ, Thin (late P) ω := by
  apply thin_ae
  · intro N
    constructor
    · intro i
      change MeasurableSet ({ω | P N ω i}ᶜ ∩ {ω | ∃ M, P M ω i})
      rw [Set.ofPred_exists]
      exact (hm N i).compl.inter (.iUnion fun M => hm M i)
    intro k
    obtain ⟨T,ht,hs'⟩ := h.move k
    refine ⟨T,ht,?_⟩
    filter_upwards [hs'] with ω hw i
    simp only [late,Set.mem_ofPred_eq,hs k ω (T ω) hw.1 hw.2]
  · exact fun _ _ hl ω hw => ⟨fun hp' => hw.1 (hp hl ω 0 hp'),hw.2⟩
  filter_upwards with ω
  by_cases he : ∃ M, P M ω 0
  · obtain ⟨M,hM⟩ := he
    filter_upwards [eventually_ge_atTop M] with N hN
    exact fun hw => hw.1 (hp hN ω 0 hM)
  exact Eventually.of_forall fun _ hw => he hw.2

def onTime (U τ : Ω → ℤ → ℝ) (K C N : ℕ) (ω : Ω) (i : ℤ) : Prop :=
  ∀ m ≥ N, U ω (i+(m:ℕ))-U ω i ≤ C*sampleTime (τ ω) K m

theorem SpaceLaw.onTime [IsFiniteMeasure μ] (h : SpaceLaw μ U τ) :
    ∀ᵐ ω ∂μ, ∀ K C, Thin (late (onTime U τ K C)) ω := by
  apply ae_all_iff.mpr
  intro K
  apply ae_all_iff.mpr
  intro C
  apply late_thin h
  · intro N i
    unfold Rank.onTime
    rw [Set.ofPred_forall]
    exact .iInter fun m => (MeasurableSet.const _).imp
      (measurableSet_le ((h.positions _).sub (h.positions _))
        (measurable_const.mul (h.times _)))
  · exact fun _ _ h _ _ he m hm => he m (h.trans hm)
  intro k ω ω' ht hs N i
  simp only [Rank.onTime,sampleTime,ht,hs,add_assoc]

end Directions.BandGap.Lift.Rank
