module

public import Directions.Reduction.BandGapTangentStable

/-!
# Finite upper bound for sample pairs close to any observable compact set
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

variable {P : Finset ℂ} {Q L : ℕ}

/-- Ordered sample pairs near a compact set in the product plane. -/
def closePairs (P : Finset ℂ) (K : Set (ℂ × ℂ)) (δ : ℝ) :=
  (P ×ˢ P).filter (Near K δ)

theorem close_offdiag (hs : Stable K δ r) (hd : 0 < δ) :
    closePairs P K δ ⊆ P.offDiag := by
  intro e he
  obtain ⟨hprod,hnear⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp hprod
  exact mem_offDiag.mpr ⟨hx,hy,(hs e e hnear hnear rfl (by rwa [dist_self])).1⟩

theorem close_decodes {T : Finset ℝ} (hp : Regular P)
    (hs : Stable K δ r) (hd : 0 < δ) (hr : 0 < r) (ht : Resolves T δ) :
    Decodes P (closePairs P K δ) L T (tile r) (phase r) := by
  intro e he f hf hc hg hx ha
  have hclose := block_close hp (close_offdiag hs hd he) (close_offdiag hs hd hf) ht hc hg
  exact tile_recover hr (hs e f (mem_filter.mp he).2 (mem_filter.mp hf).2 hx hclose).2 ha

theorem observable_sparse (hq : 0 < Q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ K : Set (ℂ × ℂ), IsCompact K → Observable K →
      ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ,
      ∀ P : Finset ℂ, Regular P → N ≤ P.card → (lines P).card ≤ 2*P.card →
        ¬ Chief P 2 → Coarse P R (2*(Q:ℝ)*L)⁻¹ →
        Q * (closePairs P K δ).card ≤ Q * (P.card * J) + 8 * P.card^2 := by
  obtain ⟨L,N,hL,hu⟩ := sparse_decoding hq
  refine ⟨L,N,hL,?_⟩
  intro K hk ho R hR
  have hr : 0 < R/2 := by positivity
  obtain ⟨δ,hd,hs⟩ := compact_stable hk ho hr
  obtain ⟨T,ht⟩ := finite_cuts hd
  refine ⟨δ,hd,T.card*L,?_⟩
  intro P hp hn hm hchief hc
  have hh := small_tiles (L := L) (Q := Q) hc hr (by linarith)
    (by positivity) (le_of_eq (mul_inv_cancel₀ (by positivity)))
  exact hu P hp hn hm hchief _ (close_offdiag hs hd) _ _ T hh (close_decodes hp hs hd hr ht)

end BandGap

end Directions
