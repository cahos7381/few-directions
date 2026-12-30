module

public import Lift30.Local.LocalBounds

/-!
# The two empirical sums agree asymptotically

Both sums use the same finite subset of ordered particle pairs. The
subset may depend on the scale and on the sample. Only the weak limits
will require the chosen subsets to exhaust the relevant labels.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι F Z : Type*} [MetricSpace F] [MetricSpace Z] [CompactSpace Z]
    {r : CrossingRow} {l : Filter ι} {N : ι → ℕ} {V : ℤ → F}
    {d : F → F → Z → Z} {S : ι → ℤ → Z} {Y : ι → ℤ × ℤ → Z}
    {P : ι → Finset (ℤ × ℤ)}

theorem CrossingRow.MeanDrift.match_tests (hdrift : r.MeanDrift l N)
    (hn : ∀ n, 0 < N n)
    (hY : ∀ n, ∀ p : ℤ × ℤ, p.1 ≠ p.2 →
      Y n p = d (V p.1) (V p.2) (S n (r.label p.1 p.2))) :
    RankMatch l (fun q : Marks F => q.1.1) (fun q => q.2.1)
      (fun q => d q.1.2 q.2.2) offDiagonal (r.startSum V N Y P) (r.eventSum V N S P) := by
  intro G hg hs hgate
  obtain ⟨R,hr⟩ := r.localization hs hgate d
  obtain ⟨g,hg₀,hg₁,hg₂⟩ := hdrift R
  let H (p : MarkedPair F Z) := (G p : ℝ)
  have hc : Continuous H := NNReal.continuous_coe.comp hg
  have hk : HasCompactSupport H := hs.comp_left (g := fun x : ℝ≥0 => (x:ℝ)) rfl
  let A (n : ι) := r.start V (N n) (Y n)
  let B (n : ι) := markedMap (fun q : Marks F => q.1.1) (fun q => q.2.1)
    (fun q => d q.1.2 q.2.2) ∘ r.event V (N n) (S n)
  refine mean_pair_drift hc hk (A := A) (B := B) (N := fun n => (N n:ℝ)) P
    (W := fun n => intWindow R (N n)) (g := g) (R := 2*R+1)
    (fun n => by exact_mod_cast hn n) (by positivity)
    (fun n => intWindow_ratio R (hn n)) hg₀ hg₂ ?_
  intro n p _ hne
  obtain ⟨h₁,h₂,hk,hij⟩ := hr (N n) (hn n) V (Y n) (S n) p
    (fun h => hne (congrArg (fun x : ℝ≥0 => (x:ℝ)) h))
  exact ⟨h₁,h₂,r.marked_nearby (hn n) (hY n p hij) rfl (hg₀ n _ h₁) (hg₀ n _ h₂)
    (hg₁ n _ h₁ _ hk) (hg₁ n _ h₂ _ hk)⟩

theorem CrossingRow.MeanDrift.identity [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
    [MeasurableSpace Z] [BorelSpace Z] [l.NeBot] {μ : Measure (ℝ × F)} [IsProbabilityMeasure μ]
    {H : Z → ℝ} {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z}
    (hdrift : r.MeanDrift l N) (hn : ∀ n, 0 < N n)
    (hY : ∀ n, ∀ p : ℤ × ℤ, p.1 ≠ p.2 →
      Y n p = d (V p.1) (V p.2) (S n (r.label p.1 p.2)))
    (hx : AtomlessAxis μ) (hy : ∀ y : F, ∀ᵐ q ∂μ, q.2 ≠ y)
    (hH : Measurable H) (hL : EvalMeasurable L) (hb : ∀ t, L t univ ≤ 1)
    (hlive : ¬∀ᵐ t : ℝ, L t {z | 0 < H z} = 0)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ a b, M a b univ ≤ 1)
    (hD : Measurable (fun q : (F × F) × Z => d q.1.1 q.1.2 q.2))
    (hcont : ∀ V W, V ≠ W → ∀ z : Z,
      ContinuousAt (fun q : (F × F) × Z => d q.1.1 q.1.2 q.2) ((V,W),z))
    (hscale : ∀ V W, V ≠ W → ∀ z, H (d V W z) = dist V W*H z)
    (ht : RankLimits l (μ.prod μ) (fun q => q.1.1) (fun q => q.2.1) L M
      (r.startSum V N Y P) (r.eventSum V N S P)) :
    PairIdentity μ H d L M :=
  identity_of_rankLimits hx hy hH hL hb hlive hM hm hD hcont hscale ht
    (hdrift.match_tests hn hY)

end Directions.BandGap.Lift
