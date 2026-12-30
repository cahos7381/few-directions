/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankLate

/-!
# Linear growth of the intercepts without integrability assumptions
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} {U τ : Ω → ℤ → ℝ} {ω : Ω} {K C : ℕ}

theorem Thin.small {E : ℕ → ℤ → Set Ω} (h : Thin E ω) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ᶠ n in atTop, ((badSet (E N) ω n).card:ℝ) ≤ ε*n := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := h q
  refine ⟨N,?_⟩
  filter_upwards [hN] with n hn
  let b := (badSet (E N) ω n).card
  have hb : (q:ℝ)*b ≤ n := by exact_mod_cast hn.le
  have hp : 1 ≤ q*ε := ((div_lt_iff₀ he).mp hq).le
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_left hb he.le]

theorem Comparison.light (h : Comparison (U ω) (τ ω) K C)
    (hs : Thin (late (onTime U τ K C)) ω) :
    Light (fun n => U ω n) (sampleTime (τ ω) K) C := by
  intro ε he
  obtain ⟨N,hN⟩ := hs.small he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.upper 0)
  let R := max (max 2 M) N
  have hr : N ≤ R := le_max_right ..
  have hm : M ≤ R := (le_max_right ..).trans (le_max_left ..)
  refine ⟨R,(le_max_left ..).trans (le_max_left ..),?_,?_⟩
  · intro m h'
    simpa only [zero_add,Nat.cast_zero] using hM m (hm.trans h')
  filter_upwards [hN] with n hn
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  unfold loss
  apply card_le_card_of_injOn (fun i : ℕ => (i:ℤ))
  · intro i hi
    obtain ⟨hir,hg⟩ := mem_filter.mp hi
    have hin := mem_range.mp hir
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (by dsimp; omega),?_,eventually_atTop.mp (h.upper i)⟩
    intro hok
    apply hg
    intro m h'
    simpa only [Nat.cast_add] using hok m (hr.trans h')
  exact Int.ofNat_injective.injOn

def Linear (u : ℤ → ℝ) : Prop :=
  ∃ R : ℝ, ∀ᶠ n : ℕ in atTop, u n-u 0 ≤ R*n

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Ω → Diagram} {X : Ω → ℤ → ℝ}

theorem SpaceLaw.linear (h : SpaceLaw μ U τ) (hm : MarkLaw μ D X) :
    ∀ᵐ ω ∂μ, ∀ v, Physical (D ω) (X ω) (U ω) (τ ω) v → Linear (U ω) := by
  filter_upwards [h.onTime,h.gaps.escapes,hm.windows] with ω hs he hw v hp
  have ht := hp.time_ends (hw v hp.drifts) (he hp.position hp.nonflat)
  obtain ⟨K,C,hc⟩ := (hp.forward (hw v hp.drifts)).all_origins hp.distinct ht.1
  obtain ⟨c,hc',hb⟩ := hc.lower
  have hl := hc.light (hs K C)
  have hu : Monotone (fun i : ℕ => U ω i) := fun _ _ h' => hp.position (by exact_mod_cast h')
  unfold Linear
  simpa only [Nat.cast_zero] using hl.linear hu hc' (by exact_mod_cast hc.pos)
    (by simpa only [Nat.cast_zero] using hb)

end Directions.BandGap.Lift.Rank
