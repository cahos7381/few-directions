module

public import Addenda.Configurations.LiveTableAngles

/-!
# Lift to a labelled sweep without changing the affine class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Ranging

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay Turn.Copy Cardinal
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
    {ι : Type} {a : ι} {f h : ι → ℝ}


theorem ellipse_back (h : affineClass P=affineClass Q) (he : OnEllipse Q) : OnEllipse P := by
  obtain ⟨L,rfl⟩ := affineClass_eq_iff.mp h
  obtain ⟨F,hF⟩ := he
  exact ⟨L.trans F,fun _ hx => hF _ (mem_image_of_mem _ hx)⟩

theorem escape_back (h : affineClass P=affineClass Q) (he : Moduli.Escapes Q) :
    Moduli.Escapes P := by
  obtain ⟨L,rfl⟩ := affineClass_eq_iff.mp h
  rintro N hN ⟨F,hF⟩
  apply he N hN
  refine ⟨L.symm.trans F,?_⟩
  rw [image_image,Function.comp_def]
  simpa using hF

theorem flip_class (P : Finset ℂ) (U : ℂ → ℂ) :
    affineClass (P.image (upside U))=affineClass (P.image U) := by
  let H := multiplyBy (-1) (by norm_num)
  have hh : (P.image U).image H=P.image (upside U) := by
    simp [image_image,Function.comp_def,H,show upside U=fun x => -U x from rfl]
  rw [←hh,affineClass_image]

theorem mirror (o : Drawing P U D) (he : OnEllipse (P.image U)) :
    Drawing P (upside U) D := by
  have hs : Set.InjOn Complex.re ↑(P.image (upside U)) := by
    intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    simp only [upside,neg_re,neg_inj] at h ⊢
    exact o.new.sep (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) h
  refine ⟨o.old,⟨(ellipse_back (flip_class P U) he).general,hs⟩,?_,o.inc,?_⟩
  · intro x hx y hy h
    exact o.inj hx hy (neg_inj.mp h)
  intro x hx y hy hn
  rw [upside,upside,neg_slope,o.edge x hx y hy hn]

theorem align (o : Drawing P U D) (he : OnEllipse (P.image U)) (hn : 1<P.card) :
    ∃ G,Copy.Trace P G D ∧ affineClass (P.image G)=affineClass (P.image U) := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  by_cases ht : agrees U x y
  · exact ⟨U,⟨o,o.all hx hy hne ht⟩,rfl⟩
  have hh : agrees (upside U) x y := by
    unfold agrees at *
    rw [upside,upside,neg_re,neg_re,neg_lt_neg_iff,lt_iff_not_ge (a:=(U y).re),
      (o.sep hx hy hne).le_iff_lt]
    tauto
  have hu := mirror o he
  exact ⟨_,⟨hu,hu.all hx hy hne hh⟩,flip_class P U⟩

theorem lift_match (hP : Regular P) (hu : UnitSet (P.image F)) (hn : 3≤P.card)
    (o : Copy.Match (P.image F) U V) (hv : UnitSet ((P.image F).image U)) :
    ∃ G D,Copy.Trace P G D ∧ affineClass (P.image G)=affineClass ((P.image F).image U) := by
  obtain ⟨a,b,w,r,L,h⟩ := layout_exists hP hu hn o hv
  have hc : affineClass (P.image (project F U L))=affineClass ((P.image F).image U) := by
    rw [project_image,affineClass_image]
  obtain ⟨G,hg,he⟩ := align h.drawing
    (ellipse_back hc ⟨AffineEquiv.refl ℝ ℂ,hv⟩) (by omega)
  exact ⟨G,_,hg,he.trans hc⟩

end Turn.Ranging

end Directions
