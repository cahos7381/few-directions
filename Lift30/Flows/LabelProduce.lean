/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LabelBlocks

/-!
# Producing the heavy labels simultaneously for all required tests
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K J : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
    {u τ : ℤ → ℝ} {ρ : ℝ}

theorem Generous.supply (hg : Generous R w) (hb : Base R w)
    (S : Scene R w u τ J) (ht : Row.Trend τ 1) (full : S.Full) (hρ : 0 < ρ) :
    ∃ (W : Set J) (η M : ℝ), LabelSupply S W η ρ M := by
  obtain ⟨q,hq⟩ := exists_nat_gt (64/ρ)
  obtain ⟨k,hk,he⟩ := hg.choose hb S q
  obtain ⟨A,ha,hs⟩ := hk.sparse hg hb S ht hρ hq
  obtain ⟨B,_,hm⟩ := large_meeting hb S ht k
  refine ⟨large S k,level k,max A B,?_,S.finite ht _,
    ha.trans (le_max_left ..),level_pos k,
    fun r hr => hs r ((le_max_left ..).trans_lt hr),
    fun j hj ht' => hm j hj ((le_max_right ..).trans_lt ht'),
    hg.blocks hb S ht full he,level k,level_pos k,large_rich hb S ht k⟩
  intro j _
  obtain ⟨i,l,hi⟩ := (hb.live _).mp (S.live j)
  exact ⟨i,l,(flow K).swap_ne hi,hi⟩

theorem Scene.full_of_single (S : Scene R w u τ J) (hb : Base R w) (hs : (flow K).Single w) :
    S.Full := by
  intro t ht
  obtain ⟨i,l,he⟩ := (hb.live t).mp ht
  obtain ⟨j,hj⟩ := S.complete _ _ ((flow K).swap_ne he)
  exact ⟨j,hs hj he⟩

end Lift30.Second

