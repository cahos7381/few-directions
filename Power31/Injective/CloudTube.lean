/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudCentral

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

open _root_.Lift30
namespace Secants

variable {S : Set ℝ} {T : Set MacroPoint} {G : ℝ → ℝ} {p q r : MacroPoint} {y : ℝ × ℝ}

theorem Arc.safe (h : Arc S T G) {η ε v w z : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    ∃ Q : ℝ → ℝ, ClockQuadratic Q ∧
      ∃ U : Set MacroPoint, IsOpen U ∧ central T ⊆ U ∧
        U ×ˢ U ⊆ PairSignal.safe Q η ε := by
  obtain ⟨a,b,c,he⟩ := h.macro.quadratic hv hw hz hvw hvz hwz
  let Q : ℝ → ℝ := fun t => a+b*t+c*t^2
  have hc : Continuous Q := by unfold Q; fun_prop
  refine ⟨Q,⟨a,b,c,fun _ => rfl⟩,?_⟩
  have hsub : central T ×ˢ central T ⊆ PairSignal.safe Q η ε := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    by_cases hg : |PairSignal.gap (p,q)| < η
    · exact .inr (.inr (.inl hg))
    have hne := abs_pos.mp (hη.trans_le (le_of_not_gt hg))
    refine .inr (.inr (.inr ⟨hne,?_⟩))
    rcases lt_or_ge 1 |PairSignal.time (p,q)| with ht | ht
    · exact .inl ht
    right
    have ht' := ht.trans_lt (show (1:ℝ) < 3/2 by norm_num)
    have he' : PairSignal.value (p,q) = Q (PairSignal.time (p,q)) :=
      (h.identity _ hp.1 _ hq.1 (hp.2.trans (by norm_num)) (hq.2.trans (by norm_num))
        hne ht').trans (he _ ht')
    rwa [PairSignal.error,he',sub_self,abs_zero]
  obtain ⟨U,V,hU,hV,hu,hv,h⟩ :=
    generalized_tube_lemma h.central_compact h.central_compact (PairSignal.safe_open hc) hsub
  exact ⟨U ∩ V,hU.inter hV,fun _ hp => ⟨hu hp,hv hp⟩,fun _ hz => h ⟨hz.1.1,hz.2.2⟩⟩

end Secants
end Directions.BandGap.Lift.Rank.Wild
