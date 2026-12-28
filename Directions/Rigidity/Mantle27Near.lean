module

public import Directions.Rigidity.Mantle27LandscapeHeight

/-!
# From concrete near-normal values to the real cut
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

variable {W : Set ℝ} {t : ℕ → ℝ} {c : ℝ}

def bestChart (μ : Measure ℂ) (A D : ℂ → ℝ) (b : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  bestValue μ (logDistance (project z)) A D (externalAt F z) b

theorem Landscape.away_eq (hl : Landscape μ A D b B F r) (hz : z.im ≠ 0) :
    landscapeValue μ A D F r z = bestChart μ A D b F z :=
  hl.tests.chosen_eq (hl.surface (hl.law.nonreal_log hz))

theorem Landscape.at_eq (hl : Landscape μ A D b B F r)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) :
    liftedValue μ A D F r s 0 = bestChart μ A D b F s := by
  rw [liftedValue,show liftZ s 0 = s by simp [liftZ]]
  exact hl.tests.chosen_eq (hl.surface (hl.law.real_log hv hs))

theorem Landscape.negative (hl : Landscape μ A D b B F r) (hz : z.im ≠ 0) :
    CondNegative μ (logDistance (project z)) := by
  have hc := chart_continuous z
  have hg : Integrable (sphereGauge (project z)) μ :=
    gauge_of_compact hc.measurable ((isCompact_closedBall (0:ℂ) B).image hc)
      (hl.law.bounded.mono fun p hp => mem_image_of_mem _ (by simpa))
  exact logDistance_negative hc.measurable (hl.law.nonreal hz) hg (hl.law.nonreal_log hz)

def errSeq (c : ℝ) (n : ℕ) := c+1/((n:ℝ)+1)

theorem Landscape.near (hl : Landscape μ A D b B F r)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L)
    (hq : Quiet F B W) (hW : s ∈ W) (ht : Tendsto t atTop (𝓝[>] 0))
    (he : ∀ n, 0 < t n ∧ (liftedValue μ A D F r s 0-liftedValue μ A D F r s (t n))/(π*t n) <
        c+1/((n:ℝ)+1)) :
    ∃ z, NearHeights μ A D b (logDistance (project s)) (externalAt F s)
      (bestChart μ A D b F s) (fun n => logDistance (project (liftZ s (t n))))
      (edgeKernel s ∘ t) (fun n => externalAt F (liftZ s (t n))) (normalField F s ∘ t)
      (fun n => π*t n) (errSeq c) z c := by
  choose z hz hw using fun n => hl.winner (hl.law.nonreal_log (liftZ_nonreal s (he n).1))
  have hi := hl.law.real_log hv hs
  refine ⟨z,hl.surface hi,fun _ hf => (hl.surface hi).best_le hf,
    fun n => hl.shift hv hs (he n).1,fun n => mul_pos pi_pos (he n).1,?_,?_,
    fun n => hl.negative (liftZ_nonreal s (he n).1),
    fun n => ae_of_all _ (fun _ => edgeKernel_nonneg (he n).1 _ _ _),
    (normalField_limit hq hl.law hW).comp ht,hz,?_,?_⟩
  · simpa using (tendsto_nhdsWithin_iff.mp ht).1.const_mul π
  · intro n x y
    rw [logDistance,logDistance,norm_sub_rev]
  · intro n
    have hh := (he n).2.le
    rw [hl.at_eq hv hs,liftedValue,← hw n] at hh
    exact hh
  have h₀ : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold errSeq
  simpa only [add_zero] using h₀.const_add c

theorem Landscape.cut {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ}
    (hl : Landscape μ A D b B F r) (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (hs : BoxData σ s L) (hq : Quiet F B W) (hW : s ∈ W)
    (hc : AngularData μ s c 𝒜 R) {d : ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (he : ∀ n, 0 < t n ∧ (liftedValue μ A D F r s 0-liftedValue μ A D F r s (t n))/(π*t n) <
        d+1/((n:ℝ)+1)) :
    ∃ f, Capped μ A b f ∧ projectedScore μ A D F s f = bestChart μ A D b F s ∧
      rowPair μ c R f D + rowPair μ c R f A - rowPair μ c R f f ≤ d := by
  obtain ⟨z,hz⟩ := hl.near hv hs hq hW ht he
  exact hz.cut (hc.cross (fun n => (he n).1) ht).1

end Directions.Mantle
