/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageBand
public import Lift30.Ranks.RigidityConcrete

/-!
# Normalizing positions by the real time of the last column
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank
open _root_.Lift30.Second (profile_times profile_positions profile_monotone)
variable {p : Profile} {i j : ℤ} {n : ℕ}


def occursAt (p : Profile) (n : ℕ) (i : ℤ) : Prop :=
  0 ≠ i ∧ 0 ≤ p.d.hit 0 i ∧ p.d.hit 0 i < n

theorem time_pos (h : p.Normal) : ∀ᶠ n : ℕ in atTop, 0 < p.T n := by
  filter_upwards [(profile_times h).1.eventually_const_lt zero_lt_one,
    eventually_gt_atTop 0] with n hn hp
  exact (div_pos_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp hn

theorem positions (h : p.Normal) : PositionLaw 2 id (fun n i => p.U i/p.T n) := by
  have hx : PositionLaw 2 id (fun n i => p.U i/n) := by
    simpa only [Int.cast_zero,sub_zero,zero_add,id_eq] using (profile_positions h).positions
      (N := id) (r := fun _ => 0) (B := 0) tendsto_id
      (Eventually.of_forall fun _ => by simp [_root_.Lift30.Row.axis]) 2
  have hs : Tendsto (fun n : ℕ => (n:ℝ)/p.T n) atTop (𝓝 1) := by
    simpa only [inv_one,inv_div] using (profile_times h).1.inv₀ one_ne_zero
  intro ε hε
  filter_upwards [hx (ε/4) (by positivity),(Metric.tendsto_nhds.mp hs (ε/4) (by positivity)),
    (Metric.tendsto_nhds.mp hs 1 one_pos),eventually_gt_atTop 0] with n hn h₁ h₂ h₃ i hi
  have ha := hn i hi
  have hp : 0 < (n:ℝ) := by positivity
  have hb : |(i:ℝ)/(n:ℝ)| ≤ 2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have hw : |i| ≤ (2:ℤ)*n := by
      rw [abs_le]
      simp only [_root_.Lift30.Row.axis,mem_Icc,id_eq,Nat.cast_mul,Nat.cast_ofNat] at hi
      exact hi
    exact_mod_cast hw
  rw [Real.dist_eq] at h₁ h₂
  have hc : |(n:ℝ)/p.T n| ≤ 2 := abs_le.mpr (by obtain ⟨h,h'⟩ := abs_lt.mp h₂; constructor <;> linarith)
  change |p.U i/p.T n-(i:ℝ)/n| ≤ ε
  rw [show p.U i/p.T n-(i:ℝ)/n =
    (p.U i/n-(i:ℝ)/n)*(n/p.T n)+(i:ℝ)/n*(n/p.T n-1) by
      rw [sub_mul,div_mul_div_cancel₀ hp.ne'];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hc (abs_nonneg _) (by positivity))
    (mul_le_mul hb h₁.le (abs_nonneg _) (by norm_num))).trans (by linarith)

theorem time_zero (p : Profile) : p.T 0 = 0 := by
  rw [Profile.T,clock,dial,lengthAt_zero,zero_div]

theorem pos_zero (p : Profile) : p.U 0 = 0 := by
  rw [Profile.U,reference,sub_self,zero_mul]

theorem position_ratio (p : Profile) (n : ℕ) (i : ℤ) :
    p.U i/p.T n = (p.V i-p.V 0)*(p.T (p.d.hit 0 i)/p.T n) := by
  by_cases hi : 0 = i
  · subst i
    rw [pos_zero,zero_div,sub_self,zero_mul]
  rw [Profile.U,reference,p.d.hit_symm (Ne.symm hi),← mul_div_assoc]
  rfl

end Directions.BandGap.Lift.Passage
