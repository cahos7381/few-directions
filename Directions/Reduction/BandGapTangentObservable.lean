module

public import Directions.Reduction.BandGapTangentTransfer

/-!
# A compact graph over observation data has zero product measure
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

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

/-- Almost surely the other endpoint cannot be reconstructed on a compact set
from the observation point and the connecting direction. -/
def NoReconstruction (μ : Measure ℂ) :=
  ∀ K : Set (ℂ × ℂ), IsCompact K → Observable K → μ.prod μ K = 0

theorem no_reconstruction [NullSingletonClass μ]
    (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card) (hc : ∀ i, ¬ Chief (P i) 2) :
    NoReconstruction μ := by
  intro K hk ho
  by_contra h
  have hk' := nonempty_of_measure_ne_zero h
  have hm' : 0 < (μ.prod μ).real K :=
    lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_lt_top _ _).ne).mpr h).symm
  obtain ⟨Q,hQ⟩ := exists_nat_gt (9 / (μ.prod μ).real K)
  have hq' : (0:ℝ) < Q := (by positivity : 0 < 9 / (μ.prod μ).real K).trans hQ
  have hq : 0 < Q := by exact_mod_cast hq'
  obtain ⟨L,N,hL,hu⟩ := observable_sparse hq
  obtain ⟨R,hR,_,hcoarse⟩ := coarse_scale hl hp hn hdiam
    (by positivity : 0 < (2 * (Q:ℝ) * L)⁻¹)
  obtain ⟨δ,hd,J,hJ⟩ := hu K hk ho R hR
  have hb : ∀ᶠ i in atTop, (Q:ℝ) * empiricalReal (P i) (tubeRow (P i) K δ) ≤ 9 * δ := by
    filter_upwards [hcoarse, hm, hsize.eventually (eventually_ge_atTop N),
      hsize.eventually (eventually_ge_atTop (Q*J))] with i hi hi' hn' hlarge
    exact sparse_transfer (hp i) hk' hd hlarge (hJ _ (hg i) hn' hi' (hc i) hi)
  have ht := le_of_tendsto ((product_limit hl hp hn hdiam K hd).const_mul (Q:ℝ)) hb
  have hw := (mul_le_mul_of_nonneg_left (tube_lower hk hd (μ.prod μ))
    (show (0:ℝ) ≤ Q by positivity)).trans ht
  have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm').mp hQ) hd
  linarith

end BandGap

end Directions
