module

public import Directions.Reduction.BandGapAtomDecoder

/-!
# The finite prediction bound only needs small cells at the target end
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {Q : ℕ}

theorem selective_sparse (hq : 0 < Q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ K : Set (ℂ × ℂ), IsCompact K → Observable K →
      ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ,
      ∀ P : Finset ℂ, Regular P → N ≤ P.card → (lines P).card ≤ 2*P.card →
        ¬ Chief P 2 → LocalCoarse P (Prod.snd '' K) R (2*(Q:ℝ)*L)⁻¹ →
        Q * (closePairs P K δ).card ≤ Q * (P.card * J) + 8 * P.card^2 := by
  obtain ⟨L,N,hL,hu⟩ := sparse_decoding hq
  refine ⟨L,max N (2*Q*L),hL,?_⟩
  intro K hk ho R hR
  obtain ⟨d,hd,hs⟩ := compact_stable hk ho (show 0 < R/2 by positivity)
  obtain ⟨T,ht⟩ := finite_cuts (lt_min hd hR)
  refine ⟨min d R,lt_min hd hR,T.card*L,?_⟩
  intro P hp hn hm hchief hc
  have hh : (1:ℝ) ≤ (2*(Q:ℝ)*L)⁻¹ * P.card := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : (0:ℝ) < 2*Q*L), one_mul]
    exact_mod_cast (le_max_right N (2*Q*L)).trans hn
  have hsmall : SmallCells P Q L (selective P (Prod.snd '' K) R) :=
    cap_colors (fun _ => selective_size hp hc hR hh)
      (le_of_eq (mul_inv_cancel₀ (by positivity)))
  have hs' := stable_shrink hs (min_le_left d R)
  exact hu P hp ((le_max_left _ _).trans hn) hm hchief _
    (close_offdiag hs' (lt_min hd hR)) _ _ T hsmall
    (selective_decodes hp hR hs' (lt_min hd hR) (min_le_right _ _) ht)

end BandGap

end Directions
