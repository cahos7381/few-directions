module

public import Addenda.Asymptotics.SlopeCopyDrawing

/-!
# Retaining every slope rank and every labelled edge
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


theorem chord_mem (hx : x∈P) (hy : y∈P) (he : x≠y) :
    Directions.slope x y∈slopeSet P :=
  (show Edge P (tick P x y) x y from ⟨hx,hy,he,rfl⟩).mem

variable {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Drawing P G D)
include o

theorem Drawing.slopes : slopeSet (P.image G)=(slopeSet P).image D := by
  ext a
  constructor
  · intro ha
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := from_slope ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    have he := ne_of_apply_ne G hn
    exact mem_image.mpr ⟨_,chord_mem hs ht he,(o.edge _ hs _ ht he).symm⟩
  intro ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := from_slope hd
  rw [←o.edge _ hx _ hy hn]
  exact chord_mem (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (fun e => hn (o.inj hx hy e))

theorem Drawing.count : (lines (P.image G)).card=(lines P).card := by
  rw [←slope_count o.old,←slope_count o.new,o.slopes,card_image_of_injOn o.inc.injOn]

theorem Drawing.rank (ha : a∈slopeSet P) :
    Grid.rank (slopeSet (P.image G)) (D a)=Grid.rank (slopeSet P) a := by
  have he : (slopeSet (P.image G)).filter (·<D a)=((slopeSet P).filter (·<a)).image D := by
    rw [o.slopes,filter_image]
    congr 1
    exact filter_congr (fun _ hx => o.inc.lt_iff_lt hx ha)
  rw [Grid.rank,Grid.rank,he,card_image_of_injOn (o.inc.injOn.mono (by
    intro x hx;exact (mem_filter.mp hx).1))]

theorem Drawing.tick_eq (hx : x∈P) (hy : y∈P) (he : x≠y) :
    tick (P.image G) (G x) (G y)=tick P x y := by
  rw [tick,tick,o.edge _ hx _ hy he,o.rank (chord_mem hx hy he)]

theorem Drawing.edge_iff (hx : x∈P) (hy : y∈P) :
    Edge (P.image G) i (G x) (G y) ↔ Edge P i x y := by
  constructor
  · intro h
    have hn := ne_of_apply_ne G h.ne
    exact ⟨hx,hy,hn,(o.tick_eq hx hy hn).symm.trans h.at_tick⟩
  intro h
  exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,fun e => h.ne (o.inj hx hy e),
    (o.tick_eq hx hy h.ne).trans h.at_tick⟩

end Turn.Copy

end Directions
