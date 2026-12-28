module

public import Directions.Rigidity.BandGapSightSecond

/-!
# A single diffuse normal fiber suffices at each direction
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

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}


def OnSlope (p : ℂ) (v : ℝ) (q : ℂ) := q.re ≠ p.re ∧ slope p q = v

theorem on_slope_eq (h : OnSlope p v q) : q.im = v * (q.re-p.re) + p.im := by
  obtain ⟨hne,hv⟩ := h
  rw [sight_slope hne,div_eq_iff (sub_ne_zero.mpr hne)] at hv
  linarith

theorem on_slope_unique (hq : OnSlope p v q) (hz : OnSlope p v z)
    (hx : q.re = z.re) : q = z := by
  apply Complex.ext hx
  rw [on_slope_eq hq,on_slope_eq hz,hx]

theorem x_diffuse_of_line [NullSingletonClass ρ] (h : ∀ᵐ q ∂ρ, OnSlope p v q) :
    XDiffuse ρ := by
  intro x
  by_contra hn
  obtain ⟨z,hz,he⟩ := pick_of_ae (pos_iff_ne_zero.mpr hn) h
  obtain ⟨q,hq,hq',hne⟩ := pick_of_ae (pos_iff_ne_zero.mpr hn) (h.and (ρ.ae_ne z))
  exact hne (on_slope_unique hq' he ((show q.re = x from hq).trans
    (show z.re = x from hz).symm))

def NormalFiber (μ : Measure ℂ) (γ : Measure ℝ) (v : ℝ) (p : ℂ) (ρ : Measure ℂ) :=
  ρ ≠ 0 ∧ IsFiniteMeasure ρ ∧ NullSingletonClass ρ ∧ ObserverNormal μ γ v p ρ ∧
    ∀ᵐ q ∂ρ, OnSlope p v q ∧ ∃ σ, ObserverNormal μ γ v q σ

theorem normal_fiber_between [IsFiniteMeasure μ] (h : NormalFiber μ γ v p ρ) :
    ¬ (BetweenScales γ v).Countable := by
  obtain ⟨hn,hf,ha,hp,hq⟩ := h
  have hd := x_diffuse_of_line (hq.mono fun _ hx => hx.1)
  exact sight_between_ae hn hd hp (hq.mono fun _ hx => ⟨hx.1.2,hx.2⟩)

theorem normal_fibers_flat [IsFiniteMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : ∀ᵐ v ∂γ, ∃ p ρ, NormalFiber μ γ v p ρ) :
    ∀ᵐ v ∂γ, FlatAngle γ v := by
  apply between_flat_ae
  filter_upwards [h] with v hv
  obtain ⟨p,ρ,h⟩ := hv
  exact normal_fiber_between h

end BandGap

end Directions
