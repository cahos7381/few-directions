/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.HiddenSlope

/-!
# Reading list-valued predictions from either type of short pattern
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Flow


open Function Projection

variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {J N H L l T : ℕ}
  {Q D : ℤ → ℂ} {G : Set ℂ} {X : Finset ℂ} {x y u v z t : ℤ} {W : Finset ℝ}

def Lists (P : Flow Ω) (ω : Ω) (N H : ℕ) (Q : ℤ → ℂ) (t : ℤ) (W : Finset ℝ) : Prop :=
  ∀ a ∈ Tail.axis N, ∀ b ∈ Tail.axis N, P.Near ω H t a b → slope (Q a) (Q b) ∈ W

theorem RayPlot.estimate (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hc : Projection.Clean X) (hq : ∀ i ∈ Tail.axis N, Q i ∈ X)
    (hx : x ∈ Tail.axis N) (hu : u ∈ Tail.axis N) (hy : y ∈ Tail.axis N)
    (hn : x ≠ u) (hs : P.speed ω x = P.speed ω u)
    (ha : P.Near ω H t x y) (hb : P.Near ω H t u y)
    (hw : P.Lists ω N H Q t W)
    (h : P.Rectangle ω Q N H t x u y ∨ P.Pencil ω Q N H t x u y) :
    slope (Q x) (Q u) ∈ Hidden.allowed (slopeSet X) W := by
  have hne := hp.injective.ne hx hu hn
  rcases h with h|h
  · obtain ⟨v,hv,_,_,hv',ht,_⟩ := h
    exact Hidden.rectangle _ (hc.re_ne (hq _ hx) (hq _ hu) hne)
      (hc.re_ne (hq _ hx) (hq _ hy) (hp.injective.ne hx hy ha.ne))
      (hc.re_ne (hq _ hu) (hq _ hy) (hp.injective.ne hu hy hb.ne))
      (hc.re_ne (hq _ hx) (hq _ hv) (hp.injective.ne hx hv ht.ne))
      hv' (hw _ hx _ hy ha) (hw _ hu _ hy hb) (hw _ hx _ hv ht)
      (hp.cross_diff he hc hq hx hu hy hn hs (ha.distinct he))
  obtain ⟨Y,hY,_,hn',hl,hv⟩ := h
  have h₁ : Y.image Q ⊆ X := image_subset_iff.mpr (fun _ h => hq _ (hY h))
  have h₂ : 3 ≤ (Y.image Q).card := by
    rwa [card_image_of_injOn (hp.injective.mono (coe_subset.mpr hY))]
  have h₃ (z) (hz : z ∈ Y) := (hv z hz).1
  refine Hidden.pencil hc (hq _ hx) (hq _ hu) hne h₁ hl h₂ ?_
    (hp.cross_inj he hc hq hx hY (ha.distinct he) h₃)
    (hp.cross_inj he hc hq hu hY (hb.distinct he) h₃) ?_
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    have ht := (hv _ hz).2
    exact ⟨hp.injective.ne hx (hY hz) ht.1.ne,hp.injective.ne hu (hY hz) ht.2.ne,
      hp.cross_diff he hc hq hx hu (hY hz) hn hs (ht.1.distinct he)⟩
  intro w hw'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw'
  exact ⟨hw _ hx _ (hY hz) (hv _ hz).2.1,hw _ hu _ (hY hz) (hv _ hz).2.2⟩

theorem RayPlot.patch (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hc : Projection.Clean X) (hq : ∀ i ∈ Tail.axis N, Q i ∈ X)
    (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N)
    (ha : P.Near ω H (P.contact ω x y) x y)
    (hw : P.Lists ω N H Q (P.contact ω x y) W) (h : P.Patch ω Q N H l x y) :
    ∃ u ∈ Tail.axis N, x ≠ u ∧ P.speed ω x = P.speed ω u ∧
      slope (Q x) (Q u) ∈ Hidden.allowed (slopeSet X) W ∧
      P.Near ω H (P.contact ω x y) u y ∧ P.Probes ω N H l (P.contact ω x y) x u y := by
  obtain ⟨u,hu,hn,hs,hb,hf,hz⟩ := h
  exact ⟨u,hu,hn.symm,hs.symm,hp.estimate he hc hq hx hu hy hn.symm hs.symm ha hb hw hf,hb,hz⟩

end Directions.BandGap.Lift.Rank.Wild.Flow
