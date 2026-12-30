/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildWeak

/-!
# Continuous truncations that charge an escape at full price
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

def missing (j : ℤ) (m : ℕ) : Set (State B) :=
  ⋂ k : ↥(Tail.axis m), {x | hit x.1 0 j k.val}ᶜ

theorem clopen_missing (j : ℤ) (m : ℕ) : IsClopen (missing (B:=B) j m) := by
  refine ⟨isClosed_iInter fun k => ?_,isOpen_iInter_of_finite fun k => ?_⟩
  · exact ((clopen_hit 0 j k.val).preimage continuous_fst).compl.1
  exact ((clopen_hit 0 j k.val).preimage continuous_fst).compl.2

theorem missing_iff {x : State B} (h : Valid x.1) (j : ℤ) (m : ℕ) :
    x ∈ missing j m ↔ m < (disp x.1 0 j).natAbs := by
  simp only [missing, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, ← disp_iff h]
  constructor
  · intro hn
    by_contra! hh
    have he : disp x.1 0 j ∈ Tail.axis m := by
      apply mem_Icc.mpr
      omega
    exact hn ⟨_,he⟩ rfl
  intro hm k hk
  have hh := mem_Icc.mp k.property
  omega

def fare (j : ℤ) (N : ℕ) (x : State B) : ℝ :=
  ∑ m ∈ range N, (missing j m).indicator (fun _ => (1:ℝ)) x

theorem nonneg_fare (j : ℤ) (N : ℕ) (x : State B) : 0 ≤ fare j N x :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem continuous_fare (j : ℤ) (N : ℕ) : Continuous (fare (B:=B) j N) :=
  continuous_finsetSum _ (fun m _ => continuous_const.indicator
    (by rw [(clopen_missing (B:=B) j m).frontier_eq]; simp))

theorem fare_valid {x : State B} (h : Valid x.1) (j : ℤ) (N : ℕ) :
    fare j N x = (min N (disp x.1 0 j).natAbs : ℕ) := by
  have he : {m ∈ range N | x ∈ missing j m} = range (min N (disp x.1 0 j).natAbs) := by
    ext
    simp [missing_iff h,lt_min_iff]
  simp only [fare, Set.indicator_apply, sum_boole, he, card_range]

theorem fare_escape {x : State B} {j : ℤ} (h : ¬ ∃ k, hit x.1 0 j k) (N : ℕ) :
    fare j N x = N := by
  have hm (m) : x ∈ missing j m :=
    Set.mem_iInter.mpr fun k hk => h ⟨k.val,hk⟩
  simp [fare,hm]

theorem fare_tendsto {x : State B} (h : Valid x.1) (j : ℤ) :
    Tendsto (fun N => fare j N x) atTop (𝓝 (|(disp x.1 0 j:ℝ)|)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (disp x.1 0 j).natAbs] with N hN
  rw [fare_valid h,min_eq_right hN]
  rw [← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]

end Drawing

end Directions.BandGap.Lift.Rank.Wild
