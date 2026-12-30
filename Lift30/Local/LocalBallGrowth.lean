module

public import Lift30.Local.LocalNeighbors

/-! # A dense set of bounded horizontal marks with few close neighbors -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory Metric
open scoped Classical ENNReal

namespace Directions.BandGap.Lift.LocalTriangle
open Directions.LatticeGap

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {η : ProbabilityMeasure (ℝ × E)} {v : ℤ → ℝ} {V : ℤ → E}

def closeMarks (V : ℤ → E) (δ : ℝ) (n : ℕ) (i : ℤ) :=
  (ranks n).filter fun j => dist (V j) (V i) < δ

theorem small_marks
    (hl : Tendsto (rankLaw (fun i => (v i,V i))) atTop (𝓝 η))
    (hv : ∀ y : E, ∀ᵐ p ∂(η : Measure (ℝ × E)), p.2 ≠ y) (x : E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, 16*((ranks n).filter
      fun i => dist (V i) x ≤ δ).card ≤ (ranks n).card := by
  let S (m : ℕ) := {p : ℝ × E | dist p.2 x ≤ 1/((m:ℝ)+1)}
  have hs (m : ℕ) : IsClosed (S m) :=
    isClosed_le (continuous_snd.dist continuous_const) continuous_const
  have ha : Antitone S := by
    intro m n hmn y hy
    change dist y.2 x ≤ 1/((n:ℝ)+1) at hy
    change dist y.2 x ≤ 1/((m:ℝ)+1)
    exact hy.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have ht := tendsto_measure_iInter_atTop (μ := (η : Measure (ℝ × E))) (s:=S)
    (fun n => (hs n).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  have he : (η : Measure (ℝ × E)) (⋂ m, S m) = 0 := by
    apply measure_mono_null _ (ae_iff.mp (hv x))
    intro p hp hn
    exact hn <| dist_le_zero.mp <| ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun m => Set.mem_iInter.mp hp m)
  rw [he] at ht
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const
    (show (0:ℝ≥0∞) < ((16+1:ℕ) : ℝ≥0∞)⁻¹ by simp)).exists
  exact ⟨1/((m:ℝ)+1),by positivity,closed_card hl 16 (hs m) hm⟩

theorem bounded_marks
    (hl : Tendsto (rankLaw (fun i => (v i,V i))) atTop (𝓝 η))
    (hv : ∀ y : E, ∀ᵐ p ∂(η : Measure (ℝ × E)), p.2 ≠ y) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ᶠ n in atTop, ∃ I ⊆ ranks n,
      16*((ranks n).card-I.card) ≤ (ranks n).card ∧
      (∀ i ∈ I, ‖V i‖ ≤ M) ∧
      ∀ i ∈ I, 16*(closeMarks V δ n i).card ≤ (ranks n).card := by
  obtain ⟨R,hR⟩ := (tight_of_rankLaw hl (g:=fun p => ‖p.2‖) continuous_snd.norm).bound 16
  let M := max R 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  choose ε hε ht using small_marks hl hv
  obtain ⟨S,_,hS⟩ := (isCompact_closedBall (0:E) M).elim_nhds_subcover
    (fun x => Metric.ball x (ε x/2)) (fun x _ => ball_mem_nhds x (half_pos (hε x)))
  have hs : S.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.mem_iUnion₂.mp (hS (mem_closedBall_self hm.le))
    exact ⟨x,hx⟩
  let δ := S.inf' hs (fun x => ε x/2)
  have hδ : 0 < δ := (lt_inf'_iff hs).mpr fun x _ => half_pos (hε x)
  refine ⟨M,δ,hm,hδ,?_⟩
  filter_upwards [hR,(eventually_all_finset S).mpr (fun x _ => ht x)] with n hn h
  obtain ⟨I,hI,hc,hi⟩ := hn
  have hu (i) (hi' : i ∈ I) : ‖V i‖ ≤ M := (hi i hi').trans (le_max_left ..)
  refine ⟨I,hI,by omega,hu,?_⟩
  intro i hi'
  obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp (hS (show V i ∈ closedBall (0:E) M by
    rw [mem_closedBall,dist_zero_right]; exact hu i hi'))
  have h₀ := mem_ball.mp he
  have hd : δ ≤ ε x/2 := inf'_le (fun x => ε x/2) hx
  refine le_trans ?_ (h x hx)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro j hj
  obtain ⟨hj,hji⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,by linarith only [hji,hd,h₀,dist_triangle (V j) (V i) x]⟩

end Directions.BandGap.Lift.LocalTriangle
