/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

open _root_.Lift30
namespace Secants

variable {S : Set ℝ} {T : Set MacroPoint} {G : ℝ → ℝ} {p q r : MacroPoint} {y : ℝ × ℝ}

open PairSignal

def base (p : MacroPoint) := (p.1,p.2.1)

theorem base_cont : Continuous base := by unfold base; fun_prop

structure Arc (S : Set ℝ) (T : Set MacroPoint) (G : ℝ → ℝ) : Prop where
  speed : ∀ v ∈ S, |v| ≤ 1
  compact : IsCompact S
  choices : ∀ v ∈ S, ∃ w ∈ S, v ≠ w
  closed : IsClosed T
  inside : ∀ p ∈ T, |p.1| ≤ 6 → p.2.1 ∈ S
  dense : ∀ x v, |x| ≤ 6 → v ∈ S → (x,v) ∈ closure (base '' T)
  continuous : ∀ t, |t| < 3/2 → ContinuousAt G t
  identity : ∀ p ∈ T, ∀ q ∈ T, |p.1| ≤ 6 → |q.1| ≤ 6 →
    PairSignal.gap (p,q) ≠ 0 → |time (p,q)| < 3/2 → value (p,q) = G (time (p,q))

def tilt (y z : ℝ × ℝ) := (y.1-z.1)/(y.2-z.2)

theorem tilt_at {z : ℝ × ℝ} (h : y.2 ≠ z.2) : ContinuousAt (tilt y) z :=
  (continuous_const.sub continuous_fst).continuousAt.div
    (continuous_const.sub continuous_snd).continuousAt (sub_ne_zero.mpr h)

theorem tilt_along {z : ℝ × ℝ} (h : y.2 ≠ z.2) :
    ContinuousAt (fun u => tilt u z) y :=
  (continuous_fst.sub continuous_const).continuousAt.div
    (continuous_snd.sub continuous_const).continuousAt (sub_ne_zero.mpr h)

def Good (y : ℝ × ℝ) (p : MacroPoint) :=
  y.2 ≠ p.2.1 ∧ |tilt y (base p)| < 3/2

theorem Good.eventually (h : Good y p) :
    ∀ᶠ a in 𝓝 y, Good a p :=
  (continuous_snd.continuousAt.eventually_ne h.1).and
    ((tilt_along (z:=base p) h.1).abs.eventually_lt continuousAt_const h.2)

theorem Arc.anchor (h : Arc S T G) (hx : |y.1| ≤ 5) (hv : y.2 ∈ S)
    (t : ℝ) (ht : |t| ≤ 1/4) :
    ∃ p ∈ T, |p.1| ≤ 6 ∧ Good y p ∧ |tilt y (base p) - t| < 1/16 := by
  obtain ⟨w,hw,hne⟩ := h.choices y.2 hv
  let z := (y.1-t*(y.2-w),w)
  have hz : |z.1| < 6 := by
    have hu := abs_sub y.1 (t*(y.2-w))
    rw [abs_mul] at hu
    have hw' : |y.2-w| ≤ 2 := by linarith [abs_sub y.2 w,h.speed _ hv,h.speed _ hw]
    change |y.1-t*(y.2-w)| < 6
    linarith only [hu,hx,mul_le_mul ht hw' (abs_nonneg _) (by norm_num)]
  have he : tilt y z = t := by
    change (y.1-(y.1-t*(y.2-w)))/(y.2-w) = t
    apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
    ring
  have h₁ : ∀ᶠ u in 𝓝 z, |u.1| < 6 :=
    continuous_fst.continuousAt.abs.eventually_lt continuousAt_const hz
  have h₂ : ∀ᶠ u in 𝓝 z, u.2 ≠ y.2 :=
    continuous_snd.continuousAt.eventually_ne hne.symm
  have h₃ : ∀ᶠ u in 𝓝 z, |tilt y u - t| < 1/16 :=
    ((tilt_at (z:=z) hne).sub continuousAt_const).abs.eventually_lt continuousAt_const
      (show |tilt y z-t| < 1/16 by rw [he,sub_self,abs_zero]; norm_num)
  obtain ⟨_,⟨p,hp,rfl⟩,h₁',h₂',h₃'⟩ :=
    ((mem_closure_iff_frequently.mp (h.dense _ w hz.le hw)).and_eventually
      (h₁.and (h₂.and h₃))).exists
  exact ⟨p,hp,h₁'.le,⟨h₂'.symm,by
    linarith only [abs_lt.mp h₃',abs_le.mp ht,abs_sub_abs_le_abs_sub (tilt y (base p)) t,
      h₃',ht]⟩,h₃'⟩

theorem Arc.anchors (h : Arc S T G) (hx : |y.1| ≤ 5) (hv : y.2 ∈ S) :
    ∃ p ∈ T, ∃ q ∈ T, |p.1| ≤ 6 ∧ |q.1| ≤ 6 ∧ Good y p ∧ Good y q ∧
      tilt y (base p) ≠ tilt y (base q) := by
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := h.anchor hx hv 0 (by norm_num)
  obtain ⟨q,hq,h₄,h₅,h₆⟩ := h.anchor hx hv (1/4) (by norm_num)
  exact ⟨p,hp,q,hq,h₁,h₄,h₂,h₅,by linarith only [abs_lt.mp h₃,abs_lt.mp h₆]⟩

end Secants
end Directions.BandGap.Lift.Rank.Wild
