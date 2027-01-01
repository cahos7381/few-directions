/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudArc

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

open _root_.Lift30
namespace Secants

variable {S : Set ℝ} {T : Set MacroPoint} {G : ℝ → ℝ} {p q r : MacroPoint} {y : ℝ × ℝ}

def offsetAt (G : ℝ → ℝ) (p : MacroPoint) (y : ℝ × ℝ) :=
  G (tilt y (base p)) * (y.2-p.2.1) + p.2.2.2 - tilt y (base p)*p.2.2.1

def guessA (G : ℝ → ℝ) (p q : MacroPoint) (y : ℝ × ℝ) :=
  (offsetAt G p y - offsetAt G q y) / (tilt y (base q) - tilt y (base p))

def recover (G : ℝ → ℝ) (p q : MacroPoint) (y : ℝ × ℝ) : MacroPoint :=
  (y.1,y.2,guessA G p q y,offsetAt G p y + tilt y (base p)*guessA G p q y)

theorem Arc.offset_cont (h : Arc S T G) (hp : Good y p) :
    ContinuousAt (offsetAt G p) y := by
  have ht := tilt_along (z:=base p) hp.1
  have hu := (h.continuous _ hp.2).comp (f:=fun u => tilt u (base p)) ht
  exact ((hu.mul (continuous_snd.continuousAt.sub continuousAt_const)).add
    continuousAt_const).sub (ht.mul continuousAt_const)

theorem Arc.recover_cont (h : Arc S T G) (hp : Good y p) (hq : Good y q)
    (ht : tilt y (base p) ≠ tilt y (base q)) :
    ContinuousAt (recover G p q) y := by
  have hp' := tilt_along (z:=base p) hp.1
  have hq' := tilt_along (z:=base q) hq.1
  have ha : ContinuousAt (guessA G p q) y :=
    ((h.offset_cont hp).sub (h.offset_cont hq)).div (hq'.sub hp') (sub_ne_zero.mpr ht.symm)
  exact continuous_fst.continuousAt.prodMk_nhds (continuous_snd.continuousAt.prodMk_nhds
    (ha.prodMk_nhds ((h.offset_cont hp).add (hp'.mul ha))))

theorem Arc.offset_eq (h : Arc S T G) (hp : p ∈ T) (hr : r ∈ T)
    (hx : |p.1| ≤ 6) (hz : |r.1| ≤ 6) (hg : Good (base r) p) :
    offsetAt G p (base r) = r.2.2.2 - tilt (base r) (base p) * r.2.2.1 := by
  have hn : PairSignal.gap (r,p) ≠ 0 := sub_ne_zero.mpr hg.1
  have he := (div_eq_iff hn).mp (h.identity r hr p hp hz hx hn hg.2)
  change r.2.2.2-p.2.2.2 - tilt (base r) (base p)*(r.2.2.1-p.2.2.1) =
    G (tilt (base r) (base p))*((base r).2-p.2.1) at he
  unfold offsetAt
  linarith only [he]

theorem Arc.recover_eq (h : Arc S T G) (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
    (hx : |p.1| ≤ 6) (hy : |q.1| ≤ 6) (hz : |r.1| ≤ 6)
    (h₁ : Good (base r) p) (h₂ : Good (base r) q)
    (ht : tilt (base r) (base p) ≠ tilt (base r) (base q)) :
    recover G p q (base r) = r := by
  have ha : guessA G p q (base r) = r.2.2.1 := by
    rw [guessA,h.offset_eq hp hr hx hz h₁,h.offset_eq hq hr hy hz h₂]
    apply (div_eq_iff (sub_ne_zero.mpr ht.symm)).mpr
    ring
  rw [recover,ha,h.offset_eq hp hr hx hz h₁,sub_add_cancel]
  rfl

theorem Arc.local_read (h : Arc S T G) (hx : |y.1| ≤ 5) (hv : y.2 ∈ S) :
    ∃ f : ℝ × ℝ → MacroPoint, ContinuousAt f y ∧
      ∀ᶠ z in 𝓝 y, ∀ r ∈ T, z = base r → |r.1| ≤ 6 → f z = r := by
  obtain ⟨p,hp,q,hq,h₁,h₂,h₃,h₄,ht⟩ := h.anchors hx hv
  refine ⟨_,h.recover_cont h₃ h₄ ht,?_⟩
  have hc := (tilt_along (z:=base p) h₃.1).sub (tilt_along (z:=base q) h₄.1)
  filter_upwards [h₃.eventually,h₄.eventually,hc.eventually_ne (sub_ne_zero.mpr ht)]
    with z hz hz' he r hr hr' h₅
  subst z
  exact h.recover_eq hp hq hr h₁ h₂ h₅ hz hz' (sub_ne_zero.mp he)

end Secants
end Directions.BandGap.Lift.Rank.Wild
