/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankMarks

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Every recurrent mark has sublinear forward gaps

For any prescribed starting sites k(n), a visit followed by n empty
sites has summable probability. Translation moves these events to
the disjoint events with last visit at -n before the origin.
-/

@[expose] public section
noncomputable section
open Finset Filter Function MeasureTheory
open scoped Classical ENNReal

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℤ → Set Ω}

structure Stationary (μ : Measure Ω) (E : ℤ → Set Ω) : Prop where
  sets : ∀ i, MeasurableSet (E i)
  move : ∀ j, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, ∀ i, ω ∈ E (j+i) ↔ T ω ∈ E i

def Wait (E : ℤ → Set Ω) (k : ℤ) (n : ℕ) :=
  {ω | ω ∈ E k ∧ ∀ i : ℤ, k < i → i ≤ k+n → ω ∉ E i}

namespace Stationary

theorem reflect (h : Stationary μ E) : Stationary μ (fun i => E (-i)) := by
  refine ⟨fun _ => h.sets _,?_⟩
  intro j
  obtain ⟨T,ht,hm⟩ := h.move (-j)
  refine ⟨T,ht,?_⟩
  filter_upwards [hm] with ω hw i
  simpa only [neg_add] using hw (-i)

theorem wait_set (h : Stationary μ E) (k : ℤ) (n : ℕ) : MeasurableSet (Wait E k n) := by
  change MeasurableSet (E k ∩ {ω | ∀ i : ℤ, k < i → i ≤ k+n → ω ∉ E i})
  apply (h.sets k).inter
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (MeasurableSet.const _).imp ((MeasurableSet.const _).imp (h.sets i).compl)

theorem wait_measure (h : Stationary μ E) (k : ℤ) (n : ℕ) :
    μ (Wait E k n) = μ (Wait E (-(n:ℤ)) n) := by
  obtain ⟨T,ht,hm⟩ := h.move (k+n)
  rw [← ht.measure_preimage (h.wait_set (-(n:ℤ)) n).nullMeasurableSet]
  apply measure_congr
  filter_upwards [hm] with ω hw
  change (ω ∈ E k ∧ _) ↔ (T ω ∈ E (-(n:ℤ)) ∧ _)
  have hs := hw (-(n:ℤ))
  rw [add_neg_cancel_right] at hs
  apply and_congr hs
  constructor
  · intro ha i hi hj
    rw [← hw]
    exact ha _ (by omega) (by omega)
  intro ha i hi hj
  have hn := ha (i-(k+n)) (by omega) (by omega)
  rwa [← hw,add_sub_cancel] at hn

omit [MeasurableSpace Ω] in
theorem wait_disjoint (E : ℤ → Set Ω) :
    Pairwise (Function.onFun Disjoint (fun n : ℕ => Wait E (-(n:ℤ)) n)) := by
  intro n m hne
  apply Set.disjoint_left.mpr
  intro ω hn hm
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact hm.2 _ (by omega) (by omega) hn.1
  exact hn.2 _ (by omega) (by omega) hm.1

variable [IsFiniteMeasure μ]

theorem no_wait (h : Stationary μ E) (k : ℕ → ℤ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ Wait E (k n) n := by
  apply ae_eventually_notMem
  change (∑' n, μ (Wait E (k n) n)) ≠ ∞
  simp_rw [h.wait_measure (k _)]
  rw [← measure_iUnion (wait_disjoint E) (fun _ => h.wait_set ..)]
  exact measure_ne_top _ _

theorem unbounded (h : Stationary μ E) :
    ∀ᵐ ω ∂μ, (∃ i : ℤ, ω ∈ E i) → ∃ᶠ i : ℤ in atTop, ω ∈ E i := by
  have hh := ae_all_iff.mpr fun k : ℤ => h.no_wait (fun _ => k)
  filter_upwards [hh] with ω hw hx
  apply frequently_atTop.mpr
  intro i
  by_contra! hn
  obtain ⟨j,hj,hm⟩ := Int.exists_greatest_of_bdd
    ⟨i,fun z hz => le_of_not_gt (fun ht => hn z ht.le hz)⟩ hx
  obtain ⟨n,hn⟩ := (hw j).exists
  exact hn ⟨hj,fun k h _ hk => h.not_ge (hm k hk)⟩

theorem short (h : Stationary μ E) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop, ω ∈ E k →
      ∃ l : ℕ, k < l ∧ m*(l-k) ≤ k ∧ ω ∈ E l := by
  apply ae_all_iff.mpr
  intro m
  have hu := ae_all_iff.mpr fun r : ℕ => h.no_wait (fun n => ((m*n+r:ℕ):ℤ))
  filter_upwards [hu] with ω hw hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_all_finset (range m)).mpr (fun r _ => hw r))
  filter_upwards [eventually_ge_atTop (m*N)] with k hk hke
  have hn := hN (k/m) ((Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm]))
    (k%m) (mem_range.mpr (Nat.mod_lt k hm))
  rw [Nat.div_add_mod] at hn
  have he : ∃ l : ℤ, (k:ℤ) < l ∧ l ≤ (k:ℤ) + ((k/m : ℕ):ℤ) ∧ ω ∈ E l := by
    by_contra! he
    exact hn ⟨hke,he⟩
  obtain ⟨l,hl,hl',he⟩ := he
  refine ⟨l.toNat,by omega,?_,by rwa [Int.toNat_of_nonneg (by omega)]⟩
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hm).mp (by omega)

end Stationary
end Directions.BandGap.Lift.Rank
