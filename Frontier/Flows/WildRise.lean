/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRelative

/-!
# Growth detected by three speeds without any global bound on the abscissae
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v x u τ : ℤ → ℝ} {p q r : ℤ} {c : ℝ}

theorem middle_radius (hp : v p < v q) (hr : v q < v r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < v q-v p ∧ ε < v r-v q :=
  exists_between (lt_min (sub_pos.mpr hp) (sub_pos.mpr hr)) |>.imp
    fun _ he => ⟨he.1,lt_min_iff.mp he.2⟩

theorem Windows.middle (hw : Windows d v v) (hp : v p < v q) (hr : v q < v r) (m : ℤ) :
    ∃ k, m < k ∧ v p < v k ∧ v k < v r := by
  obtain ⟨ε,he,ha,hb⟩ := middle_radius hp hr
  obtain ⟨_,hf,_⟩ := hw q ε he
  obtain ⟨k,hk,hv,_⟩ := fills_far hf m
  exact ⟨k,by exact_mod_cast hk,by linarith [abs_le.mp hv],by linarith [abs_le.mp hv]⟩

def RepeatedGaps (v x u : ℤ → ℝ) (q : ℤ) (c : ℝ) : Prop :=
  ∀ m, ∃ i k, m < i ∧ i < k ∧ v q < v i ∧ v k < v q ∧
    c*(x k-x i) ≤ u k-u i

theorem Levels.repeated (hl : Levels d x u τ) (hw : Windows d v v) (hp : v p < v q)
    (hr : v q < v r) (ht : Monotone τ) (hj : ∃ j, 0 < τ j) :
    ∃ c : ℝ, 0 < c ∧ RepeatedGaps v x u q c := by
  obtain ⟨ε,he,ha,hb⟩ := middle_radius hp hr
  obtain ⟨N,hN⟩ := hw.ordered r p he
  obtain ⟨j,hj⟩ := hj
  let t := max j (N:ℤ)
  have hpos := hj.trans_le (ht (le_max_left j (N:ℤ)))
  refine ⟨τ t,hpos,?_⟩
  intro m
  obtain ⟨i,k,hi,hk,hl',h₁,h₂⟩ := hN t (by unfold t; omega) m
  exact ⟨i,k,hi,hk,by linarith [abs_le.mp h₁],by linarith [abs_le.mp h₂],
    by linarith only [hl hl']⟩

theorem RepeatedGaps.rise (h : RepeatedGaps v x u q c) (hc : 0 < c)
    (hx : OppositeOrder v x) (hu : Monotone u) {R : ℝ} (hR : 0 < R)
    (hb : (∀ k, v k < v q → u k-u q ≤ R*(x k-x q)) ∨
      (∀ i, v q < v i → u i-u q ≤ R*(x q-x i))) :
    Tendsto u atTop atTop := by
  obtain ⟨i,k,hi,_,hi',hk',hg⟩ := h q
  have hk : 0 < u k-u q := by
    have he := mul_pos hc (sub_pos.mpr ((hx hi').trans (hx hk')))
    linarith only [he,hg,hu hi.le]
  apply spreads hu (mul_pos hc (div_pos hk hR))
  intro m
  obtain ⟨a,b,ha,hb',ha',hb'',he⟩ := h (max m k)
  obtain ⟨hm,ha''⟩ := max_lt_iff.mp ha
  refine ⟨a,b,hm,(mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr ?_) hc.le).trans he⟩
  rcases hb with hb|hb
  · linarith only [hb b hb'',hu (ha''.trans hb').le,mul_lt_mul_of_pos_left (hx ha') hR]
  linarith only [hb a ha',hu ha''.le,mul_lt_mul_of_pos_left (hx hb'') hR]

end Directions.BandGap.Lift.Rank.Wild
