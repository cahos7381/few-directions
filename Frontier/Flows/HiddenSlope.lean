/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.HiddenDrawing
public import Frontier.Windows.PacketRows
public import Frontier.Windows.PacketExtend

/-!
# Six visible directions bound the unknown direction of two particles with equal speed
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Flow


open Function Projection

variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {J N H L l T : ℕ}
  {Q D : ℤ → ℂ} {G : Set ℂ} {X : Finset ℂ} {x y u v z t : ℤ} {W : Finset ℝ}

theorem wrap_slope {x y : ℂ} (hc : Projection.Clean X) (hx : x ∈ X) (hy : y ∈ X)
    (h : x ≠ y) : wrap (slope x y) = code (y-x) := by
  rcases lt_or_gt_of_ne (hc.re_ne hx hy h) with he|he
  · exact slope_code he
  rw [slope_symm,code_sub_swap]
  exact slope_code he

theorem no_equal {x y u : ℂ} (hc : Projection.Clean X) (hx : x ∈ X) (hu : u ∈ X)
    (hy : y ∈ X) (hxy : x ≠ y) (huy : u ≠ y)
    (hn : ¬ Collinear ℝ ({x,u,y} : Set ℂ)) : slope x y ≠ slope u y := by
  intro h
  apply hn
  rw [show ({x,u,y} : Set ℂ) = {y,x,u} by rw [Set.pair_comm u, Set.insert_comm x]]
  rw [collinear_iff_code hxy.symm huy.symm,code_sub_swap x y,code_sub_swap u y,
    ←wrap_slope hc hx hy hxy,←wrap_slope hc hu hy huy,h]

theorem RayPlot.cross_diff (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hc : Projection.Clean X) (hq : ∀ i ∈ Tail.axis N, Q i ∈ X)
    (hx : x ∈ Tail.axis N) (hu : u ∈ Tail.axis N) (hy : y ∈ Tail.axis N)
    (hn : x ≠ u) (hs : P.speed ω x = P.speed ω u) (hy' : P.speed ω x ≠ P.speed ω y) :
    slope (Q x) (Q y) ≠ slope (Q u) (Q y) :=
  no_equal hc (hq _ hx) (hq _ hu) (hq _ hy)
    (hp.injective.ne hx hy (ne_of_apply_ne _ hy'))
    (hp.injective.ne hu hy (ne_of_apply_ne _ (hs ▸ hy' : P.speed ω u ≠ P.speed ω y)))
    (hp.hidden he hx hu hy hy' hs hn)

theorem RayPlot.cross_inj (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hc : Projection.Clean X) (hq : ∀ i ∈ Tail.axis N, Q i ∈ X)
    (hx : x ∈ Tail.axis N) {Y : Finset ℤ} (hY : Y ⊆ Tail.axis N)
    (hv : P.speed ω x ≠ P.speed ω y) (h : ∀ v ∈ Y, P.speed ω v = P.speed ω y) :
    Set.InjOn (slope (Q x)) ↑(Y.image Q) := by
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  by_contra hn
  have h₁ := hp.cross_diff he hc hq (hY hi) (hY hj) hx (ne_of_apply_ne _ hn)
    ((h _ hi).trans (h _ hj).symm) ((h _ hi).trans_ne hv.symm)
  exact h₁ (by rw [slope_symm,slope_symm (Q j)];exact hab)

theorem RayPlot.cross_word (hp : P.RayPlot ω J N Q D G) (hx : x ∈ Tail.axis N)
    (hy : y ∈ Tail.axis N) (hn : P.Near ω H t x y) :
    slope (Q x) (Q y) ∈ (labels H D t).image chart :=
  mem_image_of_mem chart (hp.code_near hn hx hy)

end Directions.BandGap.Lift.Rank.Wild.Flow
