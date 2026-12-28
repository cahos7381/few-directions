module

public import Directions.Reduction.BandGapAtomPower

/-!
# The normalized sample has a large central part
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P S X Y T : Finset ℂ} {x y z p q u : ℂ}

/-- The trace of the empirical covariance matrix equals two. -/
theorem total_norm_square (hn : Isotropic P) :
    ∑ z ∈ P, ‖z‖ ^ 2 = 2 * (P.card:ℝ) := by
  have he (z : ℂ) : ‖z‖ ^ 2 = (det 1 z)^2 + (along 1 z)^2 := by
    simpa [along,det] using (pythagorean norm_one z 0).symm
  simp_rw [he]
  rw [sum_add_distrib]
  change mass P (det 1) + mass P (det (-(I*1))) = _
  rw [(hn 1 norm_one).2, (hn _ (along_norm norm_one)).2, two_mul]

def core (P : Finset ℂ) := P.filter (fun z => ‖z‖ ≤ 5)

theorem mem_core : p ∈ core P ↔ p ∈ P ∧ ‖p‖ ≤ 5 := mem_filter

theorem core_subset (P : Finset ℂ) : core P ⊆ P := filter_subset _ _

/-- At least 23/25 of the sample stays within distance five of the origin. -/
theorem core_mass (hn : Isotropic P) : 23 * (P.card:ℝ) ≤ 25 * (core P).card := by
  have ht : 25 * ((P \ core P).card:ℝ) ≤ 2 * P.card := by
    rw [← total_norm_square hn, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (s := P \ core P) (g := fun z => ‖z‖^2) ?_).trans ?_
    · intro z hz
      have h := mem_sdiff.mp hz
      have hw : 5 < ‖z‖ := lt_of_not_ge (fun he => h.2 (mem_core.mpr ⟨h.1,he⟩))
      nlinarith
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
  have he : ((P \ core P).card:ℝ) + (core P).card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (core_subset P)
  linarith

theorem core_nonempty (hn : Isotropic P) (hp : P.Nonempty) : (core P).Nonempty := by
  have h : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  have hc : (0:ℝ) < (core P).card := by linarith [core_mass hn]
  exact card_pos.mp (by exact_mod_cast hc)

theorem size_outlier (hn : Isotropic P) (hx : x ∈ P) (hr : 512 < ‖x‖) :
    100 < (P.card:ℝ) := by
  have hh := single_le_sum (f := fun z => ‖z‖^2) (fun _ _ => sq_nonneg _) hx
  rw [total_norm_square hn] at hh
  nlinarith

end BandGap

end Directions
