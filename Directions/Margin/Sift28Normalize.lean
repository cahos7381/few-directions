module

public import Directions.Margin.Sift28Ambient

/-!
# A normalized counterexample sequence with no atoms and no observable graph
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

theorem normalized_member
    (h : ∀ N : ℕ, ∃ S : Finset ℂ, N ≤ S.card ∧ General S ∧
      ((lines S).card : ℝ) ≤ 1.502 * S.card ∧ ¬ Chief S 2) (i : ℕ) :
    ∃ S : Finset ℂ, i ≤ S.card ∧ S.Nonempty ∧ Regular S ∧ Isotropic S ∧
      (∀ p ∈ S, ‖p‖ ≤ 512) ∧ ((lines S).card : ℝ) ≤ 1.502 * S.card ∧ ¬ Chief S 2 := by
  obtain ⟨S,hn,hg,hm,hc⟩ := h (i+3)
  obtain ⟨F,hr,hi,hb⟩ := normalized_finite hg (by omega) (ratio_eight_fifths hm)
  refine ⟨S.image F,?_,?_,hr,hi,hb,?_,fun h' => hc (ViewPencils.pull_chief F h')⟩
  · rw [card_image_of_injective _ F.injective]
    omega
  · rw [← card_pos,card_image_of_injective _ F.injective]
    omega
  rwa [card_lines_affine,card_image_of_injective _ F.injective]

theorem normalized_sequence
    (h : ∀ N : ℕ, ∃ S : Finset ℂ, N ≤ S.card ∧ General S ∧
      ((lines S).card : ℝ) ≤ 1.502 * S.card ∧ ¬ Chief S 2) :
    ∃ (P : ℕ → Finset ℂ) (μ : Measure ℂ), Ambient P μ := by
  choose S hs hp hg hi hb hm hc using normalized_member h
  have ht : Tendsto (fun i => (S i).card) atTop atTop :=
    tendsto_atTop_mono hs tendsto_id
  obtain ⟨φ,μ,hφ,hμ,hl⟩ := bounded_subsequence hp hb
  let P := S ∘ φ
  have ht' : Tendsto (fun i => (P i).card) atTop atTop := ht.comp hφ.tendsto_atTop
  have hp' : ∀ i, (P i).Nonempty := fun i => hp (φ i)
  have hg' : ∀ i, Regular (P i) := fun i => hg (φ i)
  have hi' : ∀ i, Isotropic (P i) := fun i => hi (φ i)
  have hb' : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ 512 := fun i => hb (φ i)
  have hc' : ∀ i, ¬ Chief (P i) 2 := fun i => hc (φ i)
  obtain ⟨hd,ho,hℓ⟩ := atom_control_bounded hl hp' hi' (diameter_bound hb') hg' ht' hc'
    (fun i => ratio_eight_fifths (hm (φ i)))
  exact ⟨P,μ,ht',hp',hg',hi',hb',fun i => hm (φ i),hc',hμ,hl,hd,ho,hℓ⟩

end Directions.BandGap.Sift
