module

public import Lift30.Local.LocalClockSpread
public import Lift30.Local.LocalEscape

/-! # Realizing a growing scale by one of the clock entries -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift

open Directions.LatticeGap LocalTriangle

variable {E : Type*} [NormedField E] {N : ℕ → ℕ} {S V Y : ℤ → E}
    {g : Tail.Grid ℤ} {v u τ : ℤ → ℝ} {D : ℕ → ℝ}

theorem ClockAnnulus.grows (ha : ClockAnnulus atTop N D S) (hN : Tendsto N atTop atTop)
    (hD : ∀ n, 0 ≤ D n) (hz : ClockEscape N S) : Tendsto D atTop atTop := by
  obtain ⟨R,C,c,hc,h⟩ := ha
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨q,hq⟩ := exists_nat_gt (|C| * M)
  filter_upwards [h,hN.eventually (eventually_gt_atTop 0),
    (hz R q).eventually_lt_const hc] with n hn hp hl
  obtain ⟨T,hT,ht,hu⟩ := hn
  by_contra! hm
  have hi (i : ℤ) (hi : i ∈ T) : ‖S i‖ ≤ (q:ℝ) := by
    exact (hu i hi).2.trans ((mul_le_mul (le_abs_self C) hm.le
      (hD _) (abs_nonneg _)).trans hq.le)
  have hn' : 0 < (N n:ℝ) := Nat.cast_pos.mpr hp
  apply hl.not_ge
  unfold axisMean
  rw [le_div_iff₀ hn']
  refine ht.trans ?_
  have hw : T ⊆ (intWindow R (N n)).filter (fun i => ‖S i‖ ≤ (q:ℝ)) :=
    fun i he => mem_filter.mpr ⟨hT he,hi i he⟩
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card hw)

variable [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {η : ProbabilityMeasure (ℝ × E)}

theorem Tail.RankInput.clock_annulus_index (hp : Tail.RankInput g v u τ)
    (hl : Tendsto (rankLaw (fun i => (v i,V i))) atTop (𝓝 η))
    (hv : ∀ y : E, ∀ᵐ p ∂(η : Measure (ℝ × E)), p.2 ≠ y)
    (he : ∀ i j, i ≠ j → Y i-Y j = (V i-V j)*S (g.hit i j))
    (hN : Tendsto N atTop atTop) (hz : ClockEscape N S) :
    ∃ a : ℕ → ℤ, Tendsto (fun n => ‖S (a n)‖) atTop atTop ∧
      ClockAnnulus atTop N (fun n => ‖S (a n)‖) S := by
  obtain ⟨d,C,hC,h⟩ := many_clock_pairs hp hl hv he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hN.eventually ((eventually_gt_atTop 0).and h))
  have h₀ (n : ℕ) (hn : M ≤ n) : ∃ (a : ℤ) (T : Finset ℤ), T ⊆ intWindow d (N n) ∧
      1/(9*(2*(d:ℝ)+1))*N n ≤ (T.card:ℝ) ∧ ∀ i ∈ T,
      ‖S a‖ ≤ ‖S i‖ ∧ ‖S i‖ ≤ C^2*‖S a‖ := by
    obtain ⟨hn',I,hi,hc⟩ := hM n hn
    exact clock_spread hC hn' hi hc
  let a (n : ℕ) := if hn : M ≤ n then (h₀ n hn).choose else 0
  have ha : ClockAnnulus atTop N (fun n => ‖S (a n)‖) S := by
    refine ⟨d,C^2,1/(9*(2*(d:ℝ)+1)),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [show a n = (h₀ n hn).choose by simp only [a,dite_eq_left hn]]
    exact (h₀ n hn).choose_spec
  exact ⟨a,ha.grows hN (fun _ => norm_nonneg _) hz,ha⟩

theorem Tail.RankInput.clock_annulus (hp : Tail.RankInput g v u τ)
    (hl : Tendsto (rankLaw (fun i => (v i,V i))) atTop (𝓝 η))
    (hv : ∀ y : E, ∀ᵐ p ∂(η : Measure (ℝ × E)), p.2 ≠ y)
    (he : ∀ i j, i ≠ j → Y i-Y j = (V i-V j)*S (g.hit i j))
    (hN : Tendsto N atTop atTop) (hz : ClockEscape N S) :
    ∃ D : ℕ → ℝ, Tendsto D atTop atTop ∧ ClockAnnulus atTop N D S := by
  obtain ⟨a,ha,h⟩ := hp.clock_annulus_index hl hv he hN hz
  exact ⟨_,ha,h⟩

end Directions.BandGap.Lift
