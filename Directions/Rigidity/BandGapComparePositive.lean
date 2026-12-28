module

public import Directions.Rigidity.BandGapCompareTest

/-!
# The second observer must see positive conditional mass
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

variable {l h d e : ℝ} {A B : Bool → ℝ → ℝ}


theorem density_pos_of_cross (hf : LinearFloor m) (hm : Monotone m)
    (hp : 0 < a) (ha : TotalDensity m A a) (hb : TotalDensity m B b)
    (hc : CrossWindow A B l h) (hh : 0 < h) : 0 < b := by
  by_contra! hnp
  let d := h+1
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hd' : 0 < d := by linarith
  unfold TotalDensity at ha hb
  have hl := ha.eventually_const_lt (show a/2 < a by linarith)
  have hu := (hb.comp (radius_change hh)).eventually_lt_const
    (show b < a/(4*d) by exact hnp.trans_lt (by positivity))
  apply floor_no_decay hf hd
  filter_upwards [hl,hu,total_cross hc,floor_positive hf,
    (radius_change hh).eventually (floor_positive hf),self_mem_nhdsWithin]
    with r hv hw hx hr hr' hrpos
  have h₁ := (lt_div_iff₀ hr).mp hv
  have h₂ := (div_lt_iff₀ hr').mp hw
  have h₃ : m (h*r) ≤ m (d*r) :=
    hm (mul_le_mul_of_nonneg_right (show h ≤ d by dsimp [d];linarith)
      (show 0 < r from hrpos).le)
  have h₄ : a/2 * m r ≤ a/(4*d)*m (d*r) :=
    ((h₁.le.trans hx.2).trans h₂.le).trans
      (mul_le_mul_of_nonneg_left h₃ (by positivity))
  field_simp at h₄
  linarith

end BandGap

end Directions
