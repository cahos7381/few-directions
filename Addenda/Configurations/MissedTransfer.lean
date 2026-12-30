module

public import Addenda.Configurations.MissedExtra

/-!
# An exact exceptional order with the same entire marked sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Missed

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid Turn.Copy
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ}


theorem align_exact {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Drawing P G D)
    (h : ExactOrder (P.image G) N) (hn : 1<P.card) :
    ∃ J,Copy.Trace P J D ∧ ExactOrder (P.image J) N := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  by_cases he : agrees G x y
  · exact ⟨G,⟨o,o.all hx hy hne he⟩,h⟩
  have ht : agrees (upside G) x y := by
    unfold agrees at *
    rw [upside,upside,neg_re,neg_re,neg_lt_neg_iff,lt_iff_not_ge (a:=(G y).re),
      (o.sep hx hy hne).le_iff_lt]
    tauto
  have hu := o.upside h.fits h.1
  refine ⟨_,⟨hu,hu.all hx hy hne ht⟩,?_⟩
  let H := multiplyBy (-1) (by norm_num)
  have hh : (P.image G).image H=P.image (upside G) := by
    simp [image_image,Function.comp_def,H,show upside G=fun x => -G x from rfl]
  rw [←hh]
  exact Margin.exact_image h H

theorem exceptional (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P) (hn : 5≤P.card)
    (hf : ¬FitsOrder P (lines P).card) :
    ∃ N : ℕ,(lines P).card<N ∧ N≤ceilingSize (P.card+1) ∧
      ∃ G D,Copy.Trace P G D ∧ ExactOrder (P.image G) N := by
  have hP : Regular P := ⟨he.general,hx⟩
  have hm := n_lower hP (by omega)
  obtain ⟨F,T,ht,hu,ha⟩ := as_circle he (by omega)
  have hu' : UnitSet (P.image F) := by rw [ht];exact hu
  have hc : 1∈P.image F := by rw [ht];exact mem_coords.mpr ha
  have hcard : (P.image F).card=P.card := card_image_of_injective _ F.injective
  have hprod : (products (P.image F)).card=(lines P).card := by
    rw [prod_card,←card_lines,card_lines_affine]
  have hm' : 0<(products (P.image F)).card := by omega
  have hmiss : escape (P.image F) := by
    apply witness hu' hm'
    rw [hprod]
    rintro ⟨G,hG⟩
    exact hf ⟨F.trans G,by rw [image_image] at hG;exact hG⟩
  obtain ⟨N,hl,hb,U,V,o,hv,ho⟩ := strict_model hu' hc (by omega) hmiss
  rw [hcard] at hb
  rw [hprod] at hl
  obtain ⟨a,b,w,r,L,h⟩ := layout_exists hP hu' (by omega) o hv
  have hE : ExactOrder (P.image (project F U L)) N := by
    rw [project_image];exact Margin.exact_image ho L
  obtain ⟨J,hj,he⟩ := align_exact h.drawing hE (by omega)
  exact ⟨N,hl,hb,J,_,hj,he⟩

end Turn.Missed

end Directions
