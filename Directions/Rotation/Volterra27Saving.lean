module

public import Directions.Rotation.Volterra27Clipping

/-!
# Pointwise clipping increases the energy of the unselected remainder
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {p n u v K α β : Measure ℝ}

/-- The part subtracted from the constant term in the cost of a selected
submeasure. -/
def saving (β K : Measure ℝ) := energy β β + energy β K

variable [IsFiniteMeasure p] [IsFiniteMeasure n] [IsFiniteMeasure u] [IsFiniteMeasure v]
  [IsFiniteMeasure K] [IsFiniteMeasure α] [IsFiniteMeasure β]

theorem charge_identity (ha : Bounded α) (hb : Bounded β) (hk : Bounded K) :
    energy α (α + β + K) + energy α β = saving (α+β) K - saving β K := by
  unfold saving
  rw [energy_add_second ha (bounded_sum ha hb) hk,energy_add_first ha hb hk]
  linarith only [remainder ha hb]

theorem lifted_identity (hp : Bounded p) (hn : Bounded n) (hk : Bounded K) :
    energy (lifted p n K) (lifted p n K) = 4 * saving (p+n) K + energy K K := by
  have h := bounded_sum hp hn
  have hh := bounded_sum h h
  unfold saving lifted
  rw [energy_add_first hh hk (bounded_sum hh hk),energy_add_second hh hh hk,
    energy_add_second hk hh hk, energy_comm hk hh, energy_add_first h h hh,
    energy_add_second h h h, energy_add_first h h hk]
  ring

theorem Clipping.saving_le (hc : Clipping p n u v K)
    (hp : Bounded p) (hn : Bounded n) (hu : Bounded u) (hv : Bounded v) (hk : Bounded K) :
    saving (p+n) K ≤ saving (u+v) K := by
  have h₁ : Bounded (lifted p n K) :=
    bounded_sum (bounded_sum (bounded_sum hp hn) (bounded_sum hp hn)) hk
  have h₂ : Bounded (lifted u v K) :=
    bounded_sum (bounded_sum (bounded_sum hu hv) (bounded_sum hu hv)) hk
  have h : energy (lifted p n K) (lifted p n K) ≤ energy (lifted u v K) (lifted u v K) := by
    rw [cdf_energy h₁,cdf_energy h₂]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (lane_integrable _) (lane_integrable _) hc.lane_le) (by norm_num)
  rw [lifted_identity hp hn hk, lifted_identity hu hv hk] at h
  linarith only [h]

/-- The two input lengths are twice the unselected masses.
After clipping their difference is bounded by the mass of the middle. -/
theorem clip_lengths {a b m : ℝ} (ha : a ∈ Icc (0:ℝ) m) (hb : b ∈ Icc (0:ℝ) m)
    (hm : m ≤ 1) :
    ∃ x ∈ Icc (0:ℝ) m, ∃ y ∈ Icc (0:ℝ) m, x+y = a+b ∧ |x-y| ≤ 1-m ∧
      (a ≤ x ∨ x = y + (1-m)) ∧ (b ≤ y ∨ y = x + (1-m)) := by
  rcases lt_or_ge (1-m) (a-b) with h₁ | h₁
  · refine ⟨(a+b+(1-m))/2,?_,(a+b-(1-m))/2,?_,by ring,?_,.inr (by ring),.inl ?_⟩
    · constructor <;> linarith only [h₁,hm,ha.1,ha.2,hb.1]
    · constructor <;> linarith only [h₁,hm,ha.2,hb.1,hb.2]
    · rw [abs_le]; constructor <;> linarith
    · linarith
  rcases lt_or_ge (1-m) (b-a) with h₂ | h₂
  · refine ⟨(a+b-(1-m))/2,?_,(a+b+(1-m))/2,?_,by ring,?_,.inl ?_,.inr (by ring)⟩
    · constructor <;> linarith only [h₂,hm,hb.2,ha.1,ha.2]
    · constructor <;> linarith only [h₂,hm,hb.1,hb.2,ha.1]
    · rw [abs_le]; constructor <;> linarith
    · linarith
  exact ⟨a,ha,b,hb,rfl,abs_le.mpr ⟨by linarith, h₁⟩,.inl le_rfl,.inl le_rfl⟩

end Directions.Volterra
