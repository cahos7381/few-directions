module

public import Addenda.Asymptotics.Power28Trim

/-!
# Uniform tightness of angular counts around sampled ordered pairs
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {c v : ℝ} {P : Finset ℂ} {K L : ℕ}

theorem busy_anti (hv : K ≤ L) : busy P v L ⊆ busy P v K :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hv.trans_lt (mem_filter.mp h).2⟩

def Tight (c : ℝ) (H : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ K : ℕ, Ultimately c (fun P =>
    k*(busy P (((P.card:ℝ)^H)⁻¹) K).card ≤ P.card^2)

/-- The angular resolution exponent is independent of the limiting configuration,
the size of the sample and the requested exceptional fraction of ordered pairs. -/
theorem uniform_tight (hc : c < 2) : ∃ H : ℕ, 0 < H ∧ Tight c H := by
  obtain ⟨_,q,a,ρ,hu,hp,hρ,hq,hsc⟩ := uniform_scale hc
  let d := fullDepth a 1
  let D := loadCost d 0
  have hd : 0 < d := fullDepth_pos (by decide)
  have hD : 0 < D := by unfold D loadCost; positivity
  have hrq : ρ^D ≤ q := (pow_le_of_le_one hp.le hρ.le hD.ne').trans hq
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨H,hH,hclose⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_lt_const (pow_pos hp (104*D)))).exists
  refine ⟨H,hH,?_⟩
  intro k hk
  apply tight_of_limits (Q := fun K P =>
    k*(busy P (((P.card:ℝ)^H)⁻¹) K).card ≤ P.card^2) hc
  · exact fun _ _ _ hm h => (Nat.mul_le_mul_left _ (card_le_card (busy_anti hm))).trans h
  intro S μ Λ R h hf
  obtain ⟨_,htrim,hcut⟩ := hsc _ _ _ _ h hf
  exact angle_at h hp hρ hd hu.positive hu.tiny hu.pos le_rfl hrq hclose.le
    ((hu.along h hf).mono fun _ hi => hi.1) (passed_sparse htrim hcut) k hk

end Directions.BandGap.Escape28.Power28

