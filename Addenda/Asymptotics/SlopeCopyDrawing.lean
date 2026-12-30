module

public import Addenda.Asymptotics.SlopeCopyScale

/-!
# A labelled bijection and an increasing relabelling of all slopes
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


structure Drawing (P : Finset ℂ) (G : ℂ → ℂ) (D : ℝ → ℝ) : Prop where
  old : Regular P
  new : Regular (P.image G)
  inj : Set.InjOn G ↑P
  inc : StrictMonoOn D (slopeSet P : Set ℝ)
  edge : ∀ x∈P,∀ y∈P,x≠y → Directions.slope (G x) (G y)=D (Directions.slope x y)

variable {U V : ℂ → ℂ} (o : Layout P F U V a b w r L)
include o

theorem Layout.inj : Set.InjOn (project F U L) ↑P := by
  intro x hx y hy he
  exact F.injective (o.copy.inj (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) (L.injective he))

theorem Layout.value (hx : x∈P) (hy : y∈P) (hne : x≠y) :
    Directions.slope (project F U L x) (project F U L y)=profile F V a r (Directions.slope x y) := by
  have hx' := mem_image_of_mem F hx
  have hy' := mem_image_of_mem F hy
  have hn : U (F x)≠U (F y) := fun he => hne (F.injective (o.copy.inj hx' hy' he))
  rw [project,project,(o.cut.calculate (mem_image_of_mem _ hx') (mem_image_of_mem _ hy') hn).2,
    profile, product_label o.old hx hy hne (o.unit _ hx') (o.unit _ hy'),o.copy.prod _ hx' _ hy']

theorem Layout.drawing : Drawing P (project F U L) (profile F V a r) :=
  ⟨o.old,by rw [project_image];exact o.cut.reg,o.inj,o.strict,
    fun _ hx _ hy hn => o.value hx hy hn⟩

omit o in
theorem project_fits (L : PlaneMap) (hv : (P.image F).image U⊆roots N) :
    FitsOrder (P.image (project F U L)) N := by
  refine ⟨L.symm,?_⟩
  rwa [project_image,image_affine_symm]

omit o in
theorem drawing_exists (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P) (hn : 3≤P.card) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize P.card ∧
      ∃ G D,Drawing P G D ∧ FitsOrder (P.image G) N := by
  have hP : Regular P := ⟨he.general,hx⟩
  obtain ⟨F,hF⟩ := he
  have hu : UnitSet (P.image F) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hF _ hx
  have ha : (P.image F).Nonempty :=
    (card_pos.mp (show 0<P.card by omega)).image F
  obtain ⟨N,hN,hb,U,V,hv,o⟩ := to_roots hu ha
  rw [card_image_of_injective _ F.injective] at hb
  have hv' : UnitSet ((P.image F).image U) := fun _ hz => roots_unit hN (hv hz)
  obtain ⟨a,b,w,r,L,hl⟩ := layout_exists hP hu hn o hv'
  exact ⟨N,hN,hb,_,_,hl.drawing,project_fits L hv⟩

end Turn.Copy

end Directions
