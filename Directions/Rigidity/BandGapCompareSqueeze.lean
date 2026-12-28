module

public import Directions.Rigidity.BandGapComparePositive

/-!
# A finite positive constant separates the small and large scale ratios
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


def massRatio (m : ℝ → ℝ) (t r : ℝ) := m (t*r) / m r

def Squeezes (m : ℝ → ℝ) (l h d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ),
    massRatio m l r < d+ε ∧ d-ε < massRatio m h r

theorem ratio_cancel (ht : 0 < m (t*r)) (B : Bool → ℝ → ℝ) :
    massRatio m t r * (totalWindow B (t*r) / m (t*r)) = totalWindow B (t*r) / m r := by
  rw [mul_comm, massRatio, div_mul_div_cancel₀ ht.ne']

theorem squeeze_of_cross (hm : PositiveNear m) (hp : 0 < b)
    (ha : TotalDensity m A a) (hb : TotalDensity m B b)
    (hc : CrossWindow A B l h) (hl : 0 < l) (hh : 0 < h) :
    Squeezes m l h (a/b) := by
  unfold TotalDensity at ha hb
  have h₁ := hb.comp (radius_change hl)
  have h₂ := hb.comp (radius_change hh)
  intro ε he
  have hu := (ha.div h₁ hp.ne').eventually_lt_const (show a/b < a/b+ε by linarith)
  have hd := (ha.div h₂ hp.ne').eventually_const_lt (show a/b-ε < a/b by linarith)
  filter_upwards [hm,(radius_change hl).eventually hm,(radius_change hh).eventually hm,
    total_cross hc,h₁.eventually_const_lt hp,h₂.eventually_const_lt hp,hu,hd]
    with r hr hr₁ hr₂ ha' h₁' h₂' hu' hd'
  constructor
  · refine lt_of_le_of_lt ((le_div_iff₀ h₁').mpr ?_) hu'
    rw [Function.comp_apply,ratio_cancel hr₁]
    exact div_le_div_of_nonneg_right ha'.1 hr.le
  refine lt_of_lt_of_le hd' ((div_le_iff₀ h₂').mpr ?_)
  rw [Function.comp_apply,ratio_cancel hr₂]
  exact div_le_div_of_nonneg_right ha'.2 hr.le

theorem between_squeezes [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (ht : BetweenWitness γ v l h)
    (hl : 0 < l) (hh : 0 < h) :
    ∃ d : ℝ, 0 < d ∧ Squeezes (window γ v) l h d := by
  obtain ⟨A,B,a,b,hp,ha,hb,hc⟩ := ht
  have hm := floor_positive hf
  have ha' := total_density hm ha
  have hb' := total_density hm hb
  have hbpos := density_pos_of_cross hf (window_mono γ v) hp ha' hb' hc hh
  exact ⟨_,div_pos hp hbpos,squeeze_of_cross hm hbpos ha' hb' hc hl hh⟩

end BandGap

end Directions
