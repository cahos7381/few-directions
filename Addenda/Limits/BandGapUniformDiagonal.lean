module

public import Addenda.Limits.BandGapUniformMonotone

/-!
# A diagonal argument for one finite scale beyond the three-halves threshold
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

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

/-- The constant, exponent, and positive excess above 3/2 can be chosen
simultaneously for all large normalized samples without a chief conic. -/
theorem uniform_index :
    ∃ N : ℕ, ∀ S : Finset ℂ, Regular S → Isotropic S → N+3 ≤ S.card →
      ¬ Chief S 2 → ((lines S).card:ℝ) ≤ (3/2 + tolerance N) * S.card →
      Frost.DiskCount S ((N:ℝ)+1) (tolerance N) := by
  by_contra! h
  choose P hg hn hs hc hm hb using h
  have hp (i) : (P i).Nonempty := card_pos.mp (by have := hs i; omega)
  have ht : Tendsto (fun i => (P i).card) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => i)
      (fun i => (Nat.le_add_right i 3).trans (hs i)) tendsto_id
  have hlim (η : ℝ) (he : 0 < η) : ∀ᶠ i in atTop,
      ((lines (P i)).card:ℝ) ≤ (3/2 + η) * (P i).card := by
    filter_upwards [tolerance_zero.eventually_lt_const he] with i hi
    exact (hm i).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right hi.le _) (Nat.cast_nonneg _))
  obtain ⟨φ,μ,hφ,hμ,hl⟩ := normalized_subsequence hp hn (fun i => (hg i).gen) hlim
  have hf := hφ.tendsto_atTop
  obtain ⟨C,α,_,ha,hcount⟩ := radius_power hl (fun i => hp (φ i))
    (fun i => hn (φ i)) (fun i => hg (φ i)) (ht.comp hf) (fun i => hc (φ i))
    (fun η he => hf.eventually (hlim η he))
  have hC := (tendsto_natCast_atTop_atTop.comp hf).eventually (eventually_ge_atTop C)
  obtain ⟨i,hi,hi',hi''⟩ := (hcount.and (hC.and
    ((tolerance_zero.comp hf).eventually_lt_const ha))).exists
  change C ≤ (φ i:ℝ) at hi'
  exact hb (φ i) (disk_weaken (D := (φ i:ℝ)+1) hi (by simp) (by linarith)
    (tolerance_pos (φ i)) hi''.le)

end BandGap

end Directions
