module

public import Addenda.Asymptotics.SlopeCopySearch

/-!
# The same finite model works after every deletion of vertices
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


theorem regular_sub (hP : Regular P) (hs : S⊆P) : Regular S :=
  ⟨hP.gen.mono hs,hP.sep.mono hs⟩

theorem slope_sub (hs : S⊆P) : slopeSet S⊆slopeSet P := by
  intro a ha
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := from_slope ha
  exact chord_mem (hs hx) (hs hy) hn

variable {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Trace P G D)
include o

theorem Trace.restrict (hs : S⊆P) : Trace S G D := by
  refine ⟨⟨regular_sub o.old hs,regular_sub o.new (image_mono G hs),o.inj.mono hs,
    o.inc.mono (slope_sub hs),?_⟩,?_⟩
  · exact fun x hx y hy => o.edge _ (hs hx) _ (hs hy)
  exact fun x hx y hy => o.left _ (hs hx) _ (hs hy)

theorem Trace.every (hs : S⊆P) :
    (lines (S.image G)).card=(lines S).card ∧
    (∀ i,Wiring.holes (S.image G) i=(Wiring.holes S i).image G) ∧
    (∀ i,vacancies (S.image G) i=vacancies S i) ∧
    (∀ i,∀ x∈S,place (S.image G) i (G x)=place S i x) ∧
    (∀ i,∀ x∈S,∀ y∈S,Edge (S.image G) i (G x) (G y) ↔ Edge S i x y) := by
  have h := o.restrict hs
  exact ⟨h.count,h.unpaired,h.gaps,fun i _ hx => h.positions i hx,
    fun _ _ hx _ hy => h.edge_iff hx hy⟩

end Turn.Copy

end Directions
