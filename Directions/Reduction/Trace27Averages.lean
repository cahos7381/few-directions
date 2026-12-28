module

public import Directions.Reduction.Trace27Select

/-!
# Direct selection from ordinary mixed moments without a limiting random measure
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → Measure ℝ}
variable {γ : Measure ℝ} {S : Set (Measure ℝ)} {L R C : ℝ} {f g : Measure ℝ → ℝ}

def MeanLimit (P : Measure Ω) (Z : ℕ → Ω → Measure ℝ)
    (γ : Measure ℝ) (f : Measure ℝ → ℝ) : Prop :=
  (∀ j, Integrable (fun ω => f (Z j ω)) P) ∧
  Tendsto (fun j => ∫ ω, f (Z j ω) ∂P) atTop (𝓝 (f γ))

theorem MeanLimit.plus (hf : MeanLimit P Z γ f) (hg : MeanLimit P Z γ g) :
    MeanLimit P Z γ (fun μ => f μ + g μ) := by
  refine ⟨fun j => (hf.1 j).add (hg.1 j), ?_⟩
  simp_rw [MeasureTheory.integral_add (hf.1 _) (hg.1 _)]
  exact hf.2.add hg.2

theorem MeanLimit.minus (hf : MeanLimit P Z γ f) (hg : MeanLimit P Z γ g) :
    MeanLimit P Z γ (fun μ => f μ - g μ) := by
  refine ⟨fun j => (hf.1 j).sub (hg.1 j), ?_⟩
  simp_rw [MeasureTheory.integral_sub (hf.1 _) (hg.1 _)]
  exact hf.2.sub hg.2

theorem MeanLimit.scale (hf : MeanLimit P Z γ f) (c : ℝ) :
    MeanLimit P Z γ (fun μ => c * f μ) := by
  refine ⟨fun j => (hf.1 j).const_mul c, ?_⟩
  simp_rw [MeasureTheory.integral_const_mul]
  exact hf.2.const_mul c

theorem MeanLimit.sum {ι : Type*} {F : Finset ι} {f : ι → Measure ℝ → ℝ}
    (h : ∀ p ∈ F, MeanLimit P Z γ (f p)) :
    MeanLimit P Z γ (fun μ => ∑ p ∈ F, f p μ) := by
  have hi (j : ℕ) (p : ι) (hp : p ∈ F) : Integrable (fun ω => f p (Z j ω)) P :=
    (h p hp).1 j
  refine ⟨fun j => integrable_finsetSum F (hi j), ?_⟩
  simp_rw [integral_finsetSum F (hi _)]
  exact tendsto_finsetSum F (fun p hp => (h p hp).2)

structure CutAverages (P : Measure Ω) (Z : ℕ → Ω → Measure ℝ) (γ : Measure ℝ) : Prop where
  separated : ∀ p, MeanLimit P Z γ (pairMass p)
  low : ∀ p (h : ℝ), 0 < h → MeanLimit P Z γ (fun μ => apartSquare h μ (Iic (lo p)))
  high : ∀ p (h : ℝ), 0 < h → MeanLimit P Z γ (fun μ => apartSquare h μ (Ioi (hi p)))

theorem CutAverages.score_limit (h : CutAverages P Z γ)
    (w : CutPair) (F : Finset CutPair) (d : CutPair → ℝ) (hd : ∀ p ∈ F, 0 < d p) (t : ℝ) :
    MeanLimit P Z γ (score γ w F d t) := by
  have he (p : CutPair) (hp : p ∈ F) : MeanLimit P Z γ (cutVariance γ p (d p)) :=
    (((h.low p _ (hd p hp)).scale (rightMass p γ ^ 2)).plus
      ((h.high p _ (hd p hp)).scale (leftMass p γ ^ 2))).minus
        ((h.separated p).scale (2 * pairMass p γ))
  exact (h.separated w).minus ((MeanLimit.sum he).scale t)

/-- The sampling windows have uniformly controlled densities, apart from the
zero law used on discarded labels. -/
def OrdinaryRows (P : Measure Ω) (Z : ℕ → Ω → Measure ℝ)
    (S : Set (Measure ℝ)) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ ω ∂P, Z j ω = 0 ∨
    (Z j ω ∈ S ∧ ∃ l : ℝ, |l-L| ≤ ε ∧ RationalTests l (Z j ω))

theorem score_at_zero (γ : Measure ℝ) (w : CutPair) (F : Finset CutPair)
    (d : CutPair → ℝ) (t : ℝ) : score γ w F d t 0 = 0 := by
  simp [score, cutVariance, pairMass, leftMass, rightMass, lineCDF, apartSquare]

theorem approximates_of_average [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S L)
    (w : CutPair) (hw : 0 < pairMass w γ) : Approximates S L γ w := by
  intro F d hd t ht ε he
  let c := max 0 (score γ w F d t γ - ε)
  have hc : c < score γ w F d t γ :=
    max_lt (hw.trans_le (score_self F d w ht)) (sub_lt_self _ he)
  have hu := h.score_limit w F d hd t
  obtain ⟨j, hrows, hmean⟩ := ((hr ε he).and (hu.2.eventually (eventually_gt_nhds hc))).exists
  by_contra hbad
  have hle : ∀ᵐ ω ∂P, score γ w F d t (Z j ω) ≤ c := by
    filter_upwards [hrows] with ω hω
    rcases hω with hz|⟨hs, l, hl, ht'⟩
    · rw [hz, score_at_zero]
      exact le_max_left _ _
    by_contra! hgt
    exact hbad ⟨Z j ω, hs, l, hl, ht', (le_max_right _ _).trans hgt.le⟩
  have hu' := integral_mono_ae (hu.1 j) (integrable_const _) hle
  rw [integral_const, probReal_univ, one_smul] at hu'
  exact hmean.not_ge hu'

theorem direct_contradiction [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    [NullSingletonClass γ]
    (hs : TestedBox S R C) (hw : WindowScreen S)
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S L)
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ) :
    False :=
  selection_contradiction hs hw (approximates_of_average h hr) hd hm hl

end Trace
end Directions
