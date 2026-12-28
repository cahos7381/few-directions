module

public import Directions.Reduction.Trace27BandField

/-!
# A countable secant criterion for derivatives of monotone primitives
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {f : ℝ → ℝ} {x L h ε δ : ℝ}

def GridBound (f : ℝ → ℝ) (x L ε δ : ℝ) :=
  ∀ q : ℚ, |(q:ℝ)| < δ → |f (x+q) - f x - (q:ℝ)*L| ≤ ε*|(q:ℝ)|

theorem GridBound.extend (hg : GridBound f x L ε δ) (hm : Monotone f) (hh : |h| < δ) :
    |f (x+h) - f x - h*L| ≤ ε*|h| := by
  have hu : ∀ᶠ k : ℝ in 𝓝 h, |k| < δ := (show ContinuousAt (fun k : ℝ => |k|) h by fun_prop).tendsto.eventually
    (eventually_lt_nhds hh)
  rw [abs_le]
  constructor
  · by_contra! hn
    have hc : ContinuousAt (fun k : ℝ => f (x+h) - f x - k*L + ε*|k|) h := by fun_prop
    have hv : ∀ᶠ k : ℝ in 𝓝 h, f (x+h) - f x - k*L + ε*|k| < 0 :=
      hc.tendsto.eventually (eventually_lt_nhds (by linarith))
    obtain ⟨d,hd,hp⟩ := Metric.eventually_nhds_iff.mp (hu.and hv)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_lt_self h hd)
    have he : dist (q:ℝ) h < d := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    obtain ⟨hu',hv'⟩ := hp he
    have hw := (abs_le.mp (hg q hu')).1
    have ht := hm (add_le_add (le_refl x) hq'.le)
    linarith only [ht,hw,hv']
  · by_contra! hn
    have hc : ContinuousAt (fun k : ℝ => f (x+h) - f x - k*L - ε*|k|) h := by fun_prop
    have hv : ∀ᶠ k : ℝ in 𝓝 h, 0 < f (x+h) - f x - k*L - ε*|k| :=
      hc.tendsto.eventually (eventually_gt_nhds (by linarith))
    obtain ⟨d,hd,hp⟩ := Metric.eventually_nhds_iff.mp (hu.and hv)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right h hd)
    have he : dist (q:ℝ) h < d := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    obtain ⟨hu',hv'⟩ := hp he
    have hw := (abs_le.mp (hg q hu')).2
    have ht := hm (add_le_add (le_refl x) hq.le)
    linarith only [ht,hw,hv']

theorem secant_iff (hm : Monotone f) :
    HasDerivAt f L x ↔ ∀ i : ℕ, ∃ j : ℕ, GridBound f x L (precision i) (precision j) := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  simp only [Real.norm_eq_abs,smul_eq_mul]
  constructor
  · intro hd i
    obtain ⟨δ,hδ,hv⟩ := Metric.eventually_nhds_iff.mp (hd (precision_pos i))
    obtain ⟨j,hj⟩ := (precision_limit.eventually (eventually_lt_nhds hδ)).exists
    refine ⟨j,fun q hq => ?_⟩
    have he : dist (x+q) x < δ := by rw [Real.dist_eq,add_sub_cancel_left]; exact hq.trans hj
    simpa only [add_sub_cancel_left] using hv he
  · intro hd c hc
    obtain ⟨i,hi⟩ := (precision_limit.eventually (eventually_lt_nhds hc)).exists
    obtain ⟨j,hj⟩ := hd i
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨_,precision_pos j,?_⟩
    intro y hy
    rw [Real.dist_eq] at hy
    have he := hj.extend hm hy
    rw [add_sub_cancel] at he
    exact he.trans (mul_le_mul_of_nonneg_right hi.le (abs_nonneg _))

end CutKernel

end Trace
end Directions
