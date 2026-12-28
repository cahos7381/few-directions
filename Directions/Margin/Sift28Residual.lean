module

public import Directions.Margin.Sift28Retain

/-!
# Good finite residues occur throughout a tail at one fixed precision
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

variable {μ : Measure ℂ} {P : ℕ → Finset ℂ} {C α δ : ℝ}

/-- A good residual finite sample, with constants independent of the index. -/
structure Residual (S Q : Finset ℂ) (C α : ℝ) : Prop where
  sub : Q ⊆ S
  half : S.card ≤ 2 * Q.card
  regular : Regular Q
  ratio : ((lines Q).card : ℝ) ≤ 1.5204 * Q.card
  nochief : ¬ Chief Q 2
  count : Frost.DiskCount Q C α

theorem residual_sdiff {S A : Finset ℂ} (hg : Regular S)
    (hm : ((lines S).card : ℝ) ≤ 1.502 * S.card)
    (hc : ¬ Chief S 2) (hn : max 8 (curveLimit 4) ≤ S.card)
    (hC : 0 < C) (hs : A ⊆ S) (ha : (A.card : ℝ) ≤ 0.01205 * S.card)
    (hp : Power S A C α) : Residual S (S \ A) (2*C) α := by
  have h := retain_count hs ha
  have hd := retain_half h
  have hsub : S \ A ⊆ S := sdiff_subset
  exact ⟨hsub,hd,retain_regular hg hsub,retain_ratio hm hsub h,
    retain_nochief hg.gen hm hc hn hsub hd,retain_power hC hp hd⟩

theorem eventual_residual (h : Ambient P μ) {a : ℕ} (ha : 4 ≤ a)
    (hδ : 68 * (a:ℝ)⁻¹ ≤ δ)
    (hsmall : ∀ᶠ i in atTop, ∀ A ⊆ P i, Grouped (P i) A δ →
      (A.card : ℝ) ≤ 0.01205 * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∃ Q, Residual (P i) Q C α := by
  obtain ⟨C,α,hC,hα,he⟩ := eventual_choice h ha hδ
  refine ⟨2*C,α,by positivity,hα,?_⟩
  filter_upwards [he, hsmall, h.size.eventually (eventually_ge_atTop (max 8 (curveLimit 4)))]
    with i hi hs hn
  obtain ⟨A,hA,hg,hp⟩ := hi
  exact ⟨P i \ A,residual_sdiff (h.regular i) (h.ratio i) (h.nochief i) hn hC hA
    (hs A hA hg) hp⟩

end Directions.BandGap.Sift
