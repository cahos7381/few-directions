/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowSparse

/-!
# Distinct speeds on every component containing a triangle of exchanges
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

open Escape28.Clock

theorem three_root (ω : Ω) (t a : ℤ) : P.Three (P.root ω t a) ↔ P.Three ω := by
  have he (i : ℤ) : P.speed (P.root ω t a) (P.renumber ω t a i) = P.speed ω i :=
    P.speed_root ω t a i
  constructor
  · rintro ⟨i,k,l,hi,hk,hl⟩
    obtain ⟨x,rfl⟩ := (P.renumber_bij ω t a).2 i
    obtain ⟨y,rfl⟩ := (P.renumber_bij ω t a).2 k
    obtain ⟨z,rfl⟩ := (P.renumber_bij ω t a).2 l
    simp only [he] at hi hk hl
    exact ⟨x,y,z,hi,hk,hl⟩
  · rintro ⟨x,y,z,hi,hk,hl⟩
    exact ⟨P.renumber ω t a x,P.renumber ω t a y,P.renumber ω t a z,by rwa [he,he],
      by rwa [he,he],by rwa [he,he]⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {P}

namespace Stationary

theorem measurable_swap (h : P.Stationary μ) (t i k : ℤ) :
    MeasurableSet {ω | P.Swap ω t i k} := by
  simp only [Swap, Flip, Set.ofPred_or, Set.ofPred_and]
  exact ((measurableSet_lt (h.ranks _ _) (h.ranks _ _)).inter
    (measurableSet_lt (h.ranks _ _) (h.ranks _ _))).union
    ((measurableSet_lt (h.ranks _ _) (h.ranks _ _)).inter
      (measurableSet_lt (h.ranks _ _) (h.ranks _ _)))

theorem measurable_diff (h : P.Stationary μ) (i k : ℤ) :
    MeasurableSet {ω | P.speed ω i ≠ P.speed ω k} :=
  (measurableSet_eq_fun (h.measurable_speed i) (h.measurable_speed k)).compl

theorem measurable_three (h : P.Stationary μ) : MeasurableSet {ω | P.Three ω} := by
  simp only [Three, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => MeasurableSet.iUnion
    fun l => (h.measurable_diff i k).inter ((h.measurable_diff i l).inter (h.measurable_diff k l))

theorem measurable_follows (h : P.Stationary μ) (i k : ℤ) :
    MeasurableSet {ω | P.Follows ω i k} := by
  simp only [Follows, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter
    ((measurableSet_eq_fun (h.measurable_speed i) (h.measurable_speed k)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => h.measurable_diff i j))

theorem measurable_near (h : P.Stationary μ) (L : ℕ) (t i k : ℤ) :
    MeasurableSet {ω | P.Near ω L t i k} := by
  simp only [Near, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (h.measurable_swap _ _ _)

theorem measurable_witness (h : P.Stationary μ) (B L : ℕ) :
    MeasurableSet {ω | P.Witness ω B L} := by
  simp only [Witness, Many, Pattern, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun Z => (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ => ?_)
  exact
    (h.measurable_follows 0 u).inter ((h.measurable_swap 0 0 y).inter
      ((h.measurable_near L 0 0 z).inter ((h.measurable_near L 0 y z).inter
      ((h.measurable_near L 0 u z).inter (h.measurable_near L 0 u y)))))

theorem restrict_three (h : P.Stationary μ) :
    P.Stationary (μ.restrict {ω | P.Three ω}) := by
  refine ⟨fun i => restrict_invariant (h.time i) h.measurable_three ?_,
    fun k => restrict_invariant (h.space k) h.measurable_three ?_, h.ranks⟩
  · intro ω
    simpa only [Flow.root, Set.mem_ofPred_eq, P.space.zero] using P.three_root ω i 0
  · intro ω
    simpa only [Flow.root, Set.mem_ofPred_eq, P.time.zero] using P.three_root ω 0 k

theorem measurable_threePast (h : P.Stationary μ) (a : ℤ) :
    MeasurableSet {ω | P.ThreePast ω a} := by
  simp only [ThreePast, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => MeasurableSet.iUnion
    fun l => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((h.measurable_diff i k).inter
      ((h.measurable_diff i l).inter (h.measurable_diff k l)))))

variable [IsFiniteMeasure μ]

/-- If there are three distinct speeds, three distinct speeds occur arbitrarily
far to the right. The tail events are nested and have equal measure. -/
theorem threePast (h : P.Stationary μ) :
    ∀ᵐ ω ∂μ, P.Three ω → ∀ a, P.ThreePast ω a := by
  let E := fun a : ℤ => {ω | P.ThreePast ω a}
  have he (a : ℤ) : μ (E a) = μ (E 0) := by
    have hp : E a = P.space.move a ⁻¹' E 0 := by
      ext ω
      change P.ThreePast ω a ↔ P.ThreePast (P.space.move a ω) 0
      simp only [ThreePast,P.speed_spatial]
      constructor
      · rintro ⟨i,k,l,hi,hk,hl,h₁,h₂,h₃⟩
        exact ⟨i-a,k-a,l-a,by omega,by omega,by omega,by simpa,by simpa,by simpa⟩
      rintro ⟨i,k,l,hi,hk,hl,h₁,h₂,h₃⟩
      exact ⟨i+a,k+a,l+a,by omega,by omega,by omega,h₁,h₂,h₃⟩
    rw [hp]
    exact (h.space a).measure_preimage (h.measurable_threePast 0).nullMeasurableSet
  have heq (a b : ℤ) : ∀ᵐ ω ∂μ, a ≤ b → P.ThreePast ω a → P.ThreePast ω b := by
    by_cases hab : a ≤ b
    · have hs : E b ⊆ E a := by
        rintro ω ⟨i,k,l,hi,hk,hl,h₁,h₂,h₃⟩
        exact ⟨i,k,l,hab.trans hi,hab.trans hk,hab.trans hl,h₁,h₂,h₃⟩
      have hh := ae_eq_of_subset_of_measure_ge hs ((he a).trans (he b).symm).le
        (h.measurable_threePast b).nullMeasurableSet (measure_ne_top μ _)
      filter_upwards [hh] with ω hw
      exact fun _ ht => hw.mpr ht
    exact Eventually.of_forall fun _ he' => (hab he').elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (heq a)] with ω hw
  rintro ⟨i,k,l,h₁,h₂,h₃⟩ a
  exact hw (min a (min i (min k l))) a (min_le_left _ _)
    ⟨i,k,l,by omega,by omega,by omega,h₁,h₂,h₃⟩

variable {B : ℕ}

theorem no_witness (h : P.Stationary μ) (hs : ∀ᵐ ω ∂μ, P.Single ω)
    (hp : ∀ᵐ ω ∂μ, P.FinitePlots ω B) (L : ℕ) : ∀ᵐ ω ∂μ, ¬P.Witness ω B L := by
  apply (measure_eq_zero_iff_ae_notMem (μ := μ) (s := {ω | P.Witness ω B L})).mp
  apply null_of_intensity (D := μ.real Set.univ)
  intro q hq
  let T := L + LineBound.horizon B q (2*L+1) 17
  have ht : 0 < T := by unfold T LineBound.horizon; omega
  have he := intensity_scaled (fun w : ℕ × ℕ => h.root w.1 w.2) (h.measurable_witness B L)
    (range T ×ˢ range T) (by simp [ht.ne']) (q := q) (D := 1)
  simp only [Nat.cast_one, one_mul, card_product, card_range, ← sq] at he
  apply he
  filter_upwards [hs,hp,h.separated hs] with ω h₁ h₂ h₃
  exact (Separated.sparse (P := P) (ω := ω) h₃ h₂ h₁ (Nat.le_add_right _ _)
    hq (Nat.le_add_left _ _)).le

theorem distinct (h : P.Stationary μ) (hs : ∀ᵐ ω ∂μ, P.Single ω)
    (hp : ∀ᵐ ω ∂μ, P.FinitePlots ω B) :
    ∀ᵐ ω ∂μ, P.Three ω → Injective (P.speed ω) := by
  have hn (L : ℕ) (t a : ℤ) := (h.root t a).quasiMeasurePreserving.ae (h.no_witness hs hp L)
  filter_upwards [h.drifts,h.threePast,h.separated hs,ae_all_iff.mpr (fun L => ae_all_iff.mpr
    fun t => ae_all_iff.mpr (hn L t))] with ω hd htail he ha
  intro ht
  by_contra hi
  obtain ⟨L,t,a,hc⟩ := ht.cell hd (htail ht) hi B
  exact ha L t a ((Separated.witness (P := P) (ω := ω) he B L t a).mpr hc)

end Stationary

end Flow

end Directions.BandGap.Lift.Rank
