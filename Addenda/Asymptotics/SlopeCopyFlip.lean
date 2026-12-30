module

public import Addenda.Asymptotics.SlopeCopyOrientation

/-!
# Choosing the half-turn which matches the original horizontal order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


def upside (G : ℂ → ℂ) (x : ℂ) := -G x

variable {G : ℂ → ℂ} {D : ℝ → ℝ}

theorem flip_fits (hc : FitsOrder (P.image G) N) : FitsOrder (P.image (upside G)) N := by
  obtain ⟨F,hF⟩ := hc
  let H := multiplyBy (-1) (by norm_num)
  refine ⟨H.trans F,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  simpa [H,upside] using hF (mem_image_of_mem F (mem_image_of_mem G hu))

theorem neg_slope (x y : ℂ) : Directions.slope (-x) (-y)=Directions.slope x y := by
  rw [Directions.slope,Directions.slope,show -y- -x= -(y-x) by ring,code_neg]

variable (o : Drawing P G D)
include o

theorem Drawing.upside (hc : FitsOrder (P.image G) N) (hN : 0<N) : Drawing P (Copy.upside G) D := by
  have hs : Set.InjOn Complex.re ↑(P.image (Copy.upside G)) := by
    intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    simp only [Copy.upside,neg_re,neg_inj] at h ⊢
    exact o.new.sep (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) h
  refine ⟨o.old,⟨((flip_fits hc).ellipse hN).general,hs⟩,?_,o.inc,?_⟩
  · intro x hx y hy he
    exact o.inj hx hy (neg_inj.mp he)
  intro x hx y hy hn
  rw [Copy.upside,Copy.upside,neg_slope,o.edge x hx y hy hn]

theorem Drawing.align (hc : FitsOrder (P.image G) N) (hN : 0<N) (hn : 1<P.card) :
    ∃ J,Drawing P J D ∧ FitsOrder (P.image J) N ∧ ∀ u∈P,∀ v∈P,agrees J u v := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  by_cases h : agrees G x y
  · exact ⟨G,o,hc,o.all hx hy hne h⟩
  have ht : agrees (Copy.upside G) x y := by
    unfold agrees at *
    rw [Copy.upside,Copy.upside,neg_re,neg_re,neg_lt_neg_iff,lt_iff_not_ge (a:=(G y).re),
      (o.sep hx hy hne).le_iff_lt]
    tauto
  have hu := o.upside hc hN
  exact ⟨_,hu,flip_fits hc,hu.all hx hy hne ht⟩

end Turn.Copy

end Directions
