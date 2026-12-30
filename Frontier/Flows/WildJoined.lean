/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildPanels

/-!
# Seven witnesses keep the outside clock edge on the middle scale
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v : ℤ → ℝ} {s : Scale} {t X U : Clock}
  {h b c a e i k : ℤ} {n : ℕ}

def Joined (d : Matrix) (v : ℤ → ℝ) (n : ℕ) : Prop :=
  ∃ b c a e f g r, Panel d v n b c a e ∧ Panel d v n e f g r ∧
    v a < v r ∧ v b < v f

theorem Joined.controls (hj : Joined d v n) (hd : AccurateHits d v)
    (hs : Covers s h n) (hr : Reads s t) (he : Realizes d v t X U) (hx : RankedX v X) :
    s.le (-(n:ℤ)-1) h := by
  by_contra ho
  obtain ⟨b,c,a,e,f,g,r,h₁,h₂,ha,hb⟩ := hj
  have hg := h₁.growth hd hs ho hr he hx
  have hh := h₂.growth hd hs ho hr he hx
  obtain ⟨m,hg',hh',ha',hb',hc',hd'⟩ := (hg.and (hh.and ((hx ha).and ((hx hb).and
    ((hx h₁.bc).and (hx h₂.ae)))))).exists
  linarith

theorem shot_panel {l m u A B C E δ : ℝ} (hn : 0 < n) (hl : 10*δ < m-l)
    (hu : 10*δ < u-m) (hδ : 0 < δ)
    (hb : Shot d v n b B m δ) (hc : Shot d v n c C u δ)
    (ha : Shot d v n a A l δ) (he : Shot d v n e E m δ)
    (h₁ : C = B+3*δ) (h₂ : A = C+3*δ) (h₃ : E = A+3*δ) :
    Panel d v n b c a e := by
  refine ⟨ha.drift_lt hb (by linarith),hb.drift_lt hc (by linarith),
    ha.drift_lt he (by linarith),he.drift_lt hc (by linarith),
    ⟨hb.left_lt hc hn (by linarith),hc.left_lt ha hn (by linarith),
      ha.left_lt he hn (by linarith)⟩,
    ha.right_lt hb hn (by linarith),ha.right_lt hc hn (by linarith),
    he.right_lt hc hn (by linarith)⟩

theorem CanAim.joined (hw : CanAim d v) {l i k : ℤ} (hl : v l < v i) (hr : v i < v k) :
    ∀ᶠ n in atTop, Joined d v n := by
  let δ := min (v i - v l) (v k - v i) / 12
  have he : 0 < δ := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have h₁ : 10*δ < v i - v l := by
    unfold δ
    linarith [min_le_left (v i-v l) (v k-v i)]
  have h₂ : 10*δ < v k - v i := by
    unfold δ
    linarith [min_le_right (v i-v l) (v k-v i)]
  let z := 2*δ-v l
  filter_upwards [hw i z δ he (by unfold z; linarith),
    hw k (z+3*δ) δ he (by unfold z; linarith),
    hw l (z+6*δ) δ he (by unfold z; linarith),
    hw i (z+9*δ) δ he (by unfold z; linarith),
    hw k (z+12*δ) δ he (by unfold z; linarith),
    hw l (z+15*δ) δ he (by unfold z; linarith),
    hw i (z+18*δ) δ he (by unfold z; linarith),eventually_gt_atTop 0]
      with n hb hc ha hd hf hg hr' hn
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨a,ha⟩ := ha
  obtain ⟨e,hd⟩ := hd
  obtain ⟨f,hf⟩ := hf
  obtain ⟨g,hg⟩ := hg
  obtain ⟨r,hr'⟩ := hr'
  exact ⟨b,c,a,e,f,g,r,
    shot_panel hn h₁ h₂ he hb hc ha hd rfl (by ring) (by ring),
    shot_panel hn h₁ h₂ he hd hf hg hr' (by ring) (by ring) (by ring),
    ha.drift_lt hr' (by linarith),hb.drift_lt hf (by linarith)⟩

end Directions.BandGap.Lift.Rank.Wild
