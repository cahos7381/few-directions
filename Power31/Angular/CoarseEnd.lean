/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Central flatness from non-collapse
-/




open Coarse

/-- First forbid a long interval of ranks from lying in a tiny physical window.
Then find a small pair of anchors with controlled reciprocal separation.
Finally forbid collapse at the finer rank scale needed to iterate their translation. -/
theorem NoCollapse.coarseFlat (hc : NoCollapse) : CoarseFlat := by
  intro H ε hH he
  obtain ⟨z,hz,hz'⟩ := ratio_choice he
  let τ := 1/(2*(z:ℝ)+1)
  have hτ : 0 < τ := by unfold τ;positivity
  have ht : 0 < τ^2/4 := by positivity
  obtain ⟨σ,δ₁,N₁,hσ,hd₁,hw₁⟩ := spread_choice hc hH ht
  obtain ⟨U,hU,hu⟩ := nat_cover hσ
  have hr := anchorWidth_pos hτ hU
  obtain ⟨ρ,δ₂,N₂,hρ,hd₂,hw₂⟩ := spread_choice hc hH hr
  obtain ⟨Q,hQ,hq⟩ := nat_cover hρ
  have hp := allowance_pos hτ Q
  obtain ⟨η,δ₃,N₃,hη,hd₃,hw₃⟩ := spread_choice hc hH hp
  obtain ⟨l,hl⟩ := disc_small (show 0 < min σ η/16 from div_pos (lt_min hσ hη) (by norm_num))
  have hd := disc_pos l
  have hm := moveCost_pos l hH
  let δ := min (τ^2/4) (min δ₁ (min δ₂ (min δ₃
    (min ((anchorWidth τ U*discount l)/200) (Coarse.allowance τ Q/moveCost l H)))))
  have hδ : 0 < δ := by unfold δ;positivity
  have hδ' : δ ≤ δ := le_rfl
  unfold δ at hδ'
  simp only [le_min_iff] at hδ'
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hδ'
  obtain ⟨N₄,hN⟩ := nat_bound ht
  obtain ⟨N₅,hN'⟩ := nat_bound hp
  refine ⟨z,6*U+N₁+N₂+N₃+N₄+N₅,δ,hδ,?_⟩
  intro T a m hbig hs hf he'
  have hn : m ≤ (2*z+1)*m := Nat.le_mul_of_pos_left _ (by omega)
  have h := center_of_large hz (show 0 < m by omega) a
  refine le_trans (center_flat h hs hf h₀
    (hw₁ (by omega) hs hf he' h₁) hσ
    (hw₂ (by omega) hs hf he' h₂) hρ
    (hw₃ (by omega) hs hf he' h₃)
    (hN _ (by omega)) (hN' _ (by omega))
    hU hu (by omega) hQ hq (l:=l) ?_ ?_ ?_) hz'
  · rw [mul_comm,←le_div_iff₀ (by norm_num : (0:ℝ)<200)]
    exact he'.trans h₄
  · rw [mul_comm,←le_div_iff₀ hm]
    exact he'.trans h₅
  · linarith only [hl]

end Directions.BandGap.Lift.Polar
