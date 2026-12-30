module

public import Lift30.Flows.OneWitness
public import Lift30.Flows.MacroSupport
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FunProp

/-! # Continuous pair signals on separated velocities -/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology

/-- A position, a velocity, and their two tangent marks in velocity-first order. -/
abbrev MacroPoint := ℝ × ℝ × ℝ × ℝ

abbrev MacroPair := MacroPoint × MacroPoint

namespace PairSignal

def gap (z : MacroPair) : ℝ := z.1.2.1-z.2.2.1

def time (z : MacroPair) : ℝ := (z.1.1-z.2.1)/gap z

def value (z : MacroPair) : ℝ :=
  (z.1.2.2.2-z.2.2.2.2-time z*(z.1.2.2.1-z.2.2.2.1))/gap z

def error (F : ℝ → ℝ) (z : MacroPair) : ℝ := |value z-F (time z)|

variable {F : ℝ → ℝ} {z : MacroPair} {p q : MacroPoint} {η ε : ℝ}

theorem gap_cont : Continuous gap := by unfold gap; fun_prop

theorem time_cont (hz : gap z ≠ 0) : ContinuousAt time z := by
  unfold time
  exact (show ContinuousAt (fun p : MacroPair => p.1.1-p.2.1) z by fun_prop).div
    gap_cont.continuousAt hz

theorem value_cont (hz : gap z ≠ 0) : ContinuousAt value z := by
  unfold value
  have htime := time_cont hz
  have hgap := gap_cont.continuousAt (x:=z)
  fun_prop

theorem error_cont (hF : Continuous F) (hz : gap z ≠ 0) :
    ContinuousAt (error F) z :=
  ((value_cont hz).sub (hF.continuousAt.comp (time_cont hz))).abs

theorem bad_neighborhood (hF : Continuous F) (hpq : gap (p,q) ≠ 0)
    (ht : |time (p,q)| < 3/2) (hbad : value (p,q) ≠ F (time (p,q))) :
    ∃ ε N : ℝ, 0 < ε ∧ 0 < N ∧ ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q,
      ∀ x ∈ U, ∀ y ∈ V, gap (x,y) ≠ 0 ∧ |time (x,y)| < 3/2 ∧
        |value (x,y)| ≤ N ∧ ε ≤ error F (x,y) := by
  let ε := error F (p,q)/2
  let N := |value (p,q)|+1
  have hpos : 0 < error F (p,q) := abs_pos.mpr (sub_ne_zero.mpr hbad)
  have hε : 0 < ε := half_pos hpos
  have hN : 0 < N := by unfold N; positivity
  have h₁ := gap_cont.continuousAt.eventually_ne hpq
  have h₂ := (time_cont hpq).abs.eventually_lt continuousAt_const ht
  have h₃ := (value_cont hpq).abs.eventually_lt continuousAt_const
    (show |value (p,q)| < N by unfold N; linarith)
  have h₄ := continuousAt_const.eventually_lt (error_cont hF hpq)
    (show ε < error F (p,q) by unfold ε; linarith)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (h₁.and (h₂.and (h₃.and h₄)))
  refine ⟨ε,N,hε,hN,U,hU,V,hV,?_⟩
  intro x hx y hy
  obtain ⟨hg,ht',hv,he⟩ := h (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)
  exact ⟨hg,ht',hv.le,he.le⟩

/-- An open condition containing every admissible limiting support pair. -/
def safe (F : ℝ → ℝ) (η ε : ℝ) : Set MacroPair :=
  {z | 9/2 < |z.1.1| ∨ 9/2 < |z.2.1| ∨ |gap z| < η ∨
    (gap z ≠ 0 ∧ (1 < |time z| ∨ error F z < ε))}

theorem safe_open (hF : Continuous F) : IsOpen (safe F η ε) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change ∀ᶠ w in 𝓝 z, w ∈ safe F η ε
  rcases hz with h | h | h | ⟨hg, h | h⟩
  · have hc : ContinuousAt (fun w : MacroPair => |w.1.1|) z := by fun_prop
    exact (continuousAt_const.eventually_lt hc h).mono (fun _ e => .inl e)
  · have hc : ContinuousAt (fun w : MacroPair => |w.2.1|) z := by fun_prop
    exact (continuousAt_const.eventually_lt hc h).mono (fun _ e => .inr (.inl e))
  · exact (gap_cont.continuousAt.abs.eventually_lt continuousAt_const h).mono
      (fun _ e => .inr (.inr (.inl e)))
  · exact ((gap_cont.continuousAt.eventually_ne hg).and
      (continuousAt_const.eventually_lt (time_cont hg).abs h)).mono
      (fun _ e => .inr (.inr (.inr ⟨e.1,.inl e.2⟩)))
  · exact ((gap_cont.continuousAt.eventually_ne hg).and
      ((error_cont hF hg).eventually_lt continuousAt_const h)).mono
      (fun _ e => .inr (.inr (.inr ⟨e.1,.inr e.2⟩)))

theorem safe_error (hz : z ∈ safe F η ε)
    (hx : |z.1.1| ≤ 9/2) (hy : |z.2.1| ≤ 9/2) (hg : η ≤ |gap z|)
    (ht : |time z| ≤ 1) : error F z < ε := by
  rcases hz with h | h | h | ⟨_,h | h⟩
  · exact (hx.not_gt h).elim
  · exact (hy.not_gt h).elim
  · exact (hg.not_gt h).elim
  · exact (ht.not_gt h).elim
  exact h

end PairSignal

end Lift30
