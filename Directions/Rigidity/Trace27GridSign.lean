module

public import Directions.Rigidity.Trace27GridAverage

/-!
# The mixed derivative inequality on any strictly subharmonic square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}


def pitch (R : ℝ) (k : ℕ) := 2*R / (k+1)

theorem pitch_pos (hR : 0 < R) (k : ℕ) : 0 < pitch R k := by
  unfold pitch
  positivity

theorem pitch_exact (R : ℝ) (k : ℕ) : ((k+1:ℕ) : ℝ)*pitch R k = 2*R := by
  unfold pitch
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

theorem pitch_tends (hR : 0 < R) : Tendsto (pitch R) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (pitch_pos hR)⟩
  unfold pitch
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2*R)

theorem signed_integral (hR : 0 < R) (hu : ContDiff ℝ 2 u) (hm : 0 ≤ M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hl : ∀ z ∈ Q (R+2), 0 < lap u z) :
    (∫ z in Q R, signedMix u z) ≤ 80*R*M := by
  have ht := pitch_tends hR
  apply le_of_tendsto ((grid_integral_limit hu R).comp ht)
  filter_upwards [ht.eventually (neighbor_gain hR hu hl),ht.eventually (Ioc_mem_nhdsGT one_pos)]
    with k hg hh
  simp only [Function.comp_apply]
  rw [integral_div]
  have hp := pitch_pos hR k
  exact (div_le_iff₀ (pow_pos hp 2)).mpr (total_bound hR hu hm hx hy hp hh.2 (pitch_exact R k) hg)

theorem all_meshes (hR : 0 < R) (hu : ContDiff ℝ 2 u) (hm : 1 ≤ M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hl : ∀ z ∈ Q (R+2), 0 < lap u z) :
    GridBound R M (80*R+1) u := by
  have hlt : (∫ z in Q R, signedMix u z) < (80*R+1)*M := by
    linarith only [signed_integral hR hu (zero_le_one.trans hm) hx hy hl,hm]
  filter_upwards [(grid_integral_limit hu R).eventually (gt_mem_nhds hlt),self_mem_nhdsWithin]
    with t ht hp
  change 0 < t at hp
  rw [integral_div] at ht
  exact (div_le_iff₀ (pow_pos hp 2)).mp ht.le

end Wolff.Lattice

end Directions
