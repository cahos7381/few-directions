module

public import Directions.Reduction.Trace27ScreenLimit

/-!
# Rational windows suffice for the ordinary-slice screening theorem
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {ρ : Measure (ℝ × ℝ)} {μ Λ : Measure ℝ}
variable {s b a δ R C m L B : ℝ} {S : Set (Measure ℝ)}

theorem round_away [IsFiniteMeasure μ] (hd : 0 < δ) (hab : a < b)
    (ha : AwayMass μ δ m a b) :
    ∃ X Y : Set ℝ, Horizon X ∧ Horizon Y ∧ Ioc a b ⊆ X ∧
      gapAcross (2 / (4 / δ)) X Y ∧ (∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ 2*(b-a)) ∧
      m ≤ μ.real Y := by
  let w := min ((b-a)/2) (δ/4)
  have hw : 0 < w := lt_min (by linarith) (by linarith)
  have hu : w ≤ (b-a)/2 := min_le_left _ _
  have hv : w ≤ δ/4 := min_le_right _ _
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show a-w < a by linarith)
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (show b < b+w by linarith)
  let X := Ioc (r:ℝ) t
  have hx : Horizon X := Or.inr (Or.inl ⟨r,t,rfl⟩)
  have hi : Ioc a b ⊆ X := Ioc_subset_Ioc hr'.le ht.le
  have hj : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ 2*(b-a) := by
    intro x xh y yh
    rw [abs_sub_le_iff]
    constructor <;> linarith only [hu, hr, ht', xh.1, xh.2, yh.1, yh.2]
  have he : 2 / (4 / δ) = δ/2 := by field_simp; norm_num
  rw [he]
  rcases ha with ⟨u,hu',hm⟩|⟨u,hu',hm⟩
  · obtain ⟨v,hv',hv''⟩ := exists_rat_btwn (show u-w < u by linarith)
    refine ⟨X,Ioi (v:ℝ),hx,Or.inr (Or.inr (Or.inr ⟨v,rfl⟩)),hi,?_,hj,
      hm.trans (measureReal_mono (Ioi_subset_Ioi hv''.le))⟩
    intro x xh y yh
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    change (v:ℝ) < y at yh
    linarith only [xh.2, ht', hv, hu', hv', yh]
  · obtain ⟨v,hv',hv''⟩ := exists_rat_btwn (show u < u+w by linarith)
    refine ⟨X,Iic (v:ℝ),hx,Or.inr (Or.inr (Or.inl ⟨v,rfl⟩)),hi,?_,hj,
      hm.trans (measureReal_mono (Iic_subset_Iic.mpr hv'.le))⟩
    intro x xh y yh
    apply le_trans _ (le_abs_self _)
    change y ≤ (v:ℝ) at yh
    linarith only [xh.1, hr, hv, hu', hv'', yh]

def OrdinaryFamily (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (L : ℝ)
    (S : Set (Measure ℝ)) : Prop :=
  ∀ μ ∈ S, IsFiniteMeasure μ ∧ ∃ s b l : ℝ,
    OrdinarySlice ρ s b μ ∧ DensityAt Λ s l ∧ l ≤ L

theorem screen_of_plane [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (hs : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ L S) : WindowScreen S := by
  intro δ m hd hm q hq
  let K := 4 / δ
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨B,hb,hh⟩ := hs _ (labelFactor_pos hk hm L) q hq
  refine ⟨8*B*K, by positivity, ?_⟩
  intro μ hμ a b hab ha
  rcases eq_or_lt_of_le hab with heq|hlt
  · subst b
    simp only [Ioc_self, measureReal_empty, zero_mul, sub_self, mul_zero, add_zero]
    positivity
  obtain ⟨hfin,s,b',l,hs',hl,hc⟩ := ho μ hμ
  obtain ⟨X,Y,hx,hy,hi,hg,hj,hy'⟩ := round_away hd hlt ha
  have ht := screen_to_slice hh hb hs' hl hc hk hm (show 0 < 2*(b-a) by linarith)
    hx hy hg hj hy'
  refine (mul_le_mul_of_nonneg_right (measureReal_mono hi) hm.le).trans (ht.trans_eq ?_)
  ring

theorem plane_contradiction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Measure ℝ}
    {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ]
    [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] {M : ℝ}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S L)
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ) :
    False :=
  direct_contradiction hs (screen_of_plane hw ho) h hr hd hm hl

end Trace
end Directions
