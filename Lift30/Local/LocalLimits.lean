module

public import Lift30.Local.LocalPullback

/-!
# Two weak limits and a vanishing discrepancy imply the pair identity

The test against the crossing measure need not be assumed to belong to
the weak convergence class. This is verified from the support conditions.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι : Type*} {l : Filter ι}

theorem ofReal_lim_le [l.NeBot] {a b : ι → ℝ} {x y : ENNReal}
    (ha : Tendsto (fun n => ENNReal.ofReal (a n)) l (𝓝 x))
    (hb : Tendsto (fun n => ENNReal.ofReal (b n)) l (𝓝 y))
    (he : Tendsto (fun n => a n-b n) l (𝓝 0)) : x ≤ y := by
  have hh := hb.add (ENNReal.tendsto_ofReal he)
  rw [ENNReal.ofReal_zero,add_zero] at hh
  apply le_of_tendsto_of_tendsto' ha hh
  intro n
  simpa only [add_sub_cancel] using
    (ENNReal.ofReal_add_le (p := b n) (q := a n-b n))

theorem ofReal_lim_eq [l.NeBot] {a b : ι → ℝ} {x y : ENNReal}
    (ha : Tendsto (fun n => ENNReal.ofReal (a n)) l (𝓝 x))
    (hb : Tendsto (fun n => ENNReal.ofReal (b n)) l (𝓝 y))
    (he : Tendsto (fun n => a n-b n) l (𝓝 0)) : x = y := by
  exact le_antisymm (ofReal_lim_le ha hb he)
    (ofReal_lim_le hb ha (by simpa only [neg_sub,neg_zero] using he.neg))

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {v w : X → ℝ} {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z}
    {D : X → Z → Z} {f : (ℝ × ℝ) × X → ℝ}

abbrev RankTest (X Z : Type*) := (((ℝ × ℝ) × X) × Z) → ℝ≥0

structure RankLimits (l : Filter ι) (ν : Measure X) (v w : X → ℝ)
    (L : ℝ → Measure Z) (M : ℝ → ℝ → Measure Z)
    (A B : ι → RankTest X Z → ℝ) : Prop where
  ranks : ∀ G : RankTest X Z, Continuous G → HasCompactSupport G →
    Tendsto (fun n => ENNReal.ofReal (A n G)) l
      (𝓝 (∫⁻ p, (∫⁻ z, (G (p,z) : ENNReal) ∂M p.1.1 p.1.2) ∂(rankPlane.prod ν)))
  crossings : ∀ G : RankTest X Z, Continuous G → HasCompactSupport G →
    Tendsto (fun n => ENNReal.ofReal (B n G)) l
      (𝓝 (∫⁻ p, pairWeight v w p * (∫⁻ z, (G (p,z) : ENNReal) ∂L p.1.2) ∂(rankPlane.prod ν)))

def RankMatch (l : Filter ι) (v w : X → ℝ) (D : X → Z → Z) (f : (ℝ × ℝ) × X → ℝ)
    (A B : ι → RankTest X Z → ℝ) : Prop :=
  ∀ G : RankTest X Z, Continuous G → HasCompactSupport G →
    (∀ p ∈ tsupport G, 0 < f p.1) →
    Tendsto (fun n => A n G-B n (G ∘ markedMap v w D)) l (𝓝 0)

theorem RankLimits.compare [l.NeBot] [CompactSpace Z] {A B : ι → RankTest X Z → ℝ}
    (h : RankLimits l ν v w L M A B) (hm : RankMatch l v w D f A B)
    (hv : Continuous v) (hw : Continuous w)
    (hne : ∀ p, 0 < f p → v p.2 ≠ w p.2)
    (hD : ∀ p, 0 < f p → ∀ z : Z, ContinuousAt (Function.uncurry D) (p.2,z)) :
    CompactPairTests ν v w L M D f := by
  intro G hg hs hp
  have hc := continuous_pullback hv hw hg hs (fun p h => hD p.1 (hp p h))
  have hk := compact_pullback (D := D) hv hw hs (fun p h => hne p.1 (hp p h))
  exact ofReal_lim_eq (h.ranks G hg hs) (h.crossings _ hc hk) (hm G hg hs hp)

section Applications

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
    [BorelSpace Z] [CompactSpace Z] {μ : Measure (ℝ × F)}

theorem identity_of_rankLimits [l.NeBot] [IsProbabilityMeasure μ]
    {N : Z → ℝ} {d : F → F → Z → Z}
    {A B : ι → RankTest ((ℝ × F) × ℝ × F) Z → ℝ}
    (hx : AtomlessAxis μ) (hy : ∀ y : F, ∀ᵐ q ∂μ, q.2 ≠ y) (hN : Measurable N)
    (hL : EvalMeasurable L) (hb : ∀ t, L t univ ≤ 1)
    (hlive : ¬∀ᵐ t : ℝ, L t {z | 0 < N z} = 0)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≤ 1)
    (hD : Measurable (fun q : (F × F) × Z => d q.1.1 q.1.2 q.2))
    (hcont : ∀ V W, V ≠ W → ∀ z : Z,
      ContinuousAt (fun q : (F × F) × Z => d q.1.1 q.1.2 q.2) ((V,W),z))
    (hscale : ∀ V W, V ≠ W → ∀ z, N (d V W z) = dist V W*N z)
    (ht : RankLimits l (μ.prod μ) (fun q => q.1.1) (fun q => q.2.1) L M A B)
    (hmatch : RankMatch l (fun q => q.1.1) (fun q => q.2.1)
      (fun q => d q.1.2 q.2.2) offDiagonal A B) : PairIdentity μ N d L M := by
  refine identity_of_compactTests hx hy hN hL hb hlive hM hm hD hscale
    (ht.compare hmatch continuous_fst.fst continuous_snd.fst ?_ ?_)
  · intro p hp
    exact dist_pos.mp (pos_of_mul_pos_left hp dist_nonneg)
  intro p hp z
  have he := dist_pos.mp (pos_of_mul_pos_right hp dist_nonneg)
  exact (hcont _ _ he z).comp (x := (p.2,z))
    (f := fun q : ((ℝ × F) × ℝ × F) × Z => ((q.1.1.2,q.1.2.2),q.2))
    (((continuous_fst.fst.snd.prodMk continuous_fst.snd.snd).prodMk continuous_snd).continuousAt)

end Applications

end Directions.BandGap.Lift
