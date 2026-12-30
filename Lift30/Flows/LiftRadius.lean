/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankSparse
public import Lift30.Fields.LatticeLimits

/-!
# A local test for repeated times and long oblique lines
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap


/-- Given the time and height of each label, record a second label if it
has the same time, or if, together with a nearby witness of different
height, it belongs to a bounded-height part of a common line. -/
def linked (τ c : ℤ → ℝ) (r : ℕ) (i j : ℤ) :=
  τ (i+j) = τ i ∨
    ∃ b ∈ Tail.axis r, c (i+b) ≠ c i ∧ |c (i+j)| ≤ r ∧
      (τ (i+j)-τ i)*(c (i+b)-c i) = (τ (i+b)-τ i)*(c (i+j)-c i)

def remote (τ c : ℤ → ℝ) (r D : ℕ) (i : ℤ) :=
  ∃ j : ℤ, (D:ℤ) < |j| ∧ linked τ c r i j

def unusual (τ c : ℤ → ℝ) (r D n : ℕ) :=
  (Tail.axis n).filter (remote τ c r D)

def Regular (τ c : ℤ → ℝ) : Prop :=
  ∀ r q : ℕ, ∃ D, ∀ᶠ n in atTop, q*(unusual τ c r D n).card < n

variable {τ c : ℤ → ℝ} {r D : ℕ} {i j : ℤ}

theorem time_bound (hτ : UnitGrowth τ) (L : ℝ) :
    ∀ᶠ k : ℤ in cofinite, L < |τ k| := by
  obtain ⟨a,_,ha⟩ := hτ.bounds
  obtain ⟨N,hN⟩ := exists_nat_gt (2*L+a)
  filter_upwards [(Tail.axis N).finite_toSet.compl_mem_cofinite] with k hk
  by_contra! hh
  have he : |(k:ℝ)| < N := lt_of_le_of_lt ((ha k).trans (by gcongr)) hN
  apply hk
  simp only [mem_coe,Tail.axis,mem_Icc,← abs_le]
  exact_mod_cast he.le

theorem finite_link (hτ : UnitGrowth τ) (c : ℤ → ℝ) (r : ℕ) :
    ∀ᶠ j : ℤ in cofinite, ¬linked τ c r 0 j := by
  have he (b : ℤ) : ∀ᶠ j : ℤ in cofinite,
      c b ≠ c 0 → |c j| ≤ r →
      (τ j-τ 0)*(c b-c 0) ≠ (τ b-τ 0)*(c j-c 0) := by
    let A := (τ b-τ 0)/(c b-c 0)
    filter_upwards [time_bound hτ (|A| * (r+|c 0|)+|τ 0|)] with j hj hb hc he
    have hx : τ j = A*(c j-c 0)+τ 0 := by
      rw [← sub_eq_iff_eq_add,show A*(c j-c 0) =
        ((τ b-τ 0)*(c j-c 0))/(c b-c 0) by unfold A; ring]
      exact (eq_div_iff (sub_ne_zero.mpr hb)).mpr he
    apply hj.not_ge
    conv_lhs => rw [hx]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    gcongr
    exact (abs_sub _ _).trans (by gcongr)
  filter_upwards [time_bound hτ |τ 0|,(eventually_all_finset (Tail.axis r)).mpr
    (fun b _ => he b)] with j hj hu hl
  simp only [linked,zero_add] at hl
  rcases hl with hl|⟨b,hb,hc,hd,he⟩
  · exact hj.ne (congrArg abs hl.symm)
  exact hu b hb hc hd he

theorem near (hτ : UnitGrowth τ) (c : ℤ → ℝ) (r : ℕ) :
    ∀ᶠ D in atTop, ¬remote τ c r D 0 := by
  have hf : Set.Finite {j : ℤ | linked τ c r 0 j} := by
    simpa only [Filter.eventually_cofinite,not_not] using finite_link hτ c r
  obtain ⟨D,hD⟩ := (hf.image Int.natAbs).bddAbove
  filter_upwards [eventually_ge_atTop D] with d hd hr
  obtain ⟨j,hj,hl⟩ := hr
  have he : j.natAbs ≤ D := hD (Set.mem_image_of_mem Int.natAbs hl)
  apply hj.not_ge
  rw [← Int.natCast_natAbs]
  exact_mod_cast he.trans hd

end Directions.BandGap.Lift.Incidence
