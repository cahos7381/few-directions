/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildGauge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

structure Intact (x : State B) : Prop where
  reads : Readable x
  inj : Injective ((system B).speed x)
  exists_rec : ∃ z u, Recovered x z u

namespace Intact

theorem single (h : Intact x) : (system B).Single x := by
  obtain ⟨_,_,hr⟩ := h.reads
  exact hr.single

theorem travels (h : Intact x) : (system B).Travelling x := by
  obtain ⟨_,_,hr⟩ := h.exists_rec
  exact hr.regular.typical.moves

theorem complete (h : Intact x) : (system B).Complete x := h.travels.complete h.inj

theorem affine (h : Intact x) : ∃ z u, AffineData x z u := by
  obtain ⟨_,_,hr⟩ := h.exists_rec
  exact ⟨_,_,hr.affineData h.reads h.inj⟩

theorem intercepts (h : Intact x) (i k : ℤ) :
    Y x i - Y x k = (X x i - X x k) * incidence x i k := by
  obtain ⟨_,_,hd⟩ := h.affine
  exact hd.intercepts i k

theorem opposite (h : Intact x) : Opposite (X x) ((system B).speed x) := by
  obtain ⟨_,_,hd⟩ := h.affine
  exact hd.oriented

theorem timeOf (h : Intact x) (hi : i ≠ k) :
    (system B).Swap x ((system B).timeOf x i k) i k := by
  obtain ⟨_,hs⟩ := h.complete i k hi
  rwa [h.single.timeOf_eq hs]

theorem rotated (h : Intact x) (t a : ℤ) :
    Rotated (clockData x) (clockData ((system B).root x t a)) t := by
  obtain ⟨_,_,hh⟩ := h.reads
  exact hh.rotated t a

theorem watch_space (h : Intact x) (a : ℤ) :
    watch ((system B).space.move a x) = watch x := by
  have hm : clockData ((system B).space.move a x) = clockData x := by
    funext i k
    simpa only [Flow.root,(system B).time.zero,zero_add] using h.rotated 0 a i k
  rw [watch,hm]
  rfl

theorem incidence_space (h : Intact x) {a : ℤ} (h' : Intact ((system B).space.move a x))
    {i k : ℤ} (hi : i ≠ k) :
    incidence ((system B).space.move a x) i k = incidence x (a+i) (a+k) := by
  have hs := h.timeOf (show a+i ≠ a+k by omega)
  have hx := (system B).swap_root x 0 a ((system B).timeOf x (a+i) (a+k)) (a+i) (a+k)
  simp only [Flow.root,(system B).time.zero,(system B).initial,add_sub_cancel_left,
    zero_add] at hx
  rw [incidence,h.watch_space,h'.single.timeOf_eq (hx.mpr hs)]
  rfl

theorem shift (h : Intact x) {a : ℤ} (h' : Intact ((system B).space.move a x)) :
    (∀ i, X ((system B).space.move a x) i = X x (a+i)) ∧
      (∀ i k, Y ((system B).space.move a x) i - Y ((system B).space.move a x) k =
        Y x (a+i) - Y x (a+k)) := by
  obtain ⟨z,u,hz⟩ := h.affine
  obtain ⟨_,_,hy⟩ := h'.affine
  let y := (system B).space.move a x
  have hs (i : ℤ) : (system B).speed y i = (system B).speed x (a+i) := by
    rw [show y = _ from rfl,(system B).speed_spatial,add_comm]
  have hg : AffineData y (fun i => z (a+i)) (fun i => u (a+i)) := by
    refine ⟨h'.inj,?_,?_,hy.small⟩
    · intro i k hi
      rw [hs,hs] at hi
      exact hz.opposite hi
    intro i k
    by_cases he : i=k
    · simp [he]
    rw [hz.matchTime,h.incidence_space h' he]
  have hX (i : ℤ) : X y i = X x (a+i) := by
    rw [hg.framed,hz.framed]
    exact Gauge.frame_move (e:=Equiv.addLeft a) (a:=1) (b:=0)
      hg.opposite hz.opposite hg.inj (fun i => (hs i).symm)
      (fun i => by simp) i |>.symm
  refine ⟨hX,?_⟩
  intro i k
  by_cases hi : i=k
  · simp [hi]
  rw [h'.intercepts,h.intercepts,h.incidence_space h' hi,hX,hX]

def diagram (h : Intact x) : Diagram where
  rank := (system B).rank x
  hit := (system B).timeOf x
  bij := (system B).bij x
  order hlr hi := h.single.flip_iff hlr (h.timeOf hi)

theorem physical (h : Intact x) :
    Physical h.diagram (X x) (Y x) (watch x) ((system B).speed x) := by
  obtain ⟨z,u,hr⟩ := h.exists_rec
  obtain ⟨a,b,ha,_,hu⟩ := (hr.affineData h.reads h.inj).formulas
  refine ⟨h.travels,h.inj,h.opposite,(system B).initial x,hr.increasing,hr.zero,?_,
    h.intercepts,?_⟩
  · intro i j hij
    rw [hu,hu]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hr.ordered hij) _) ha.le
  obtain ⟨i,hi⟩ := (hr.vertical.1.eventually (eventually_gt_atTop (u 0))).exists
  refine ⟨i,0,?_⟩
  rw [hu,hu,sub_self,mul_zero]
  exact (mul_pos ha (sub_pos.mpr hi)).ne'

end Intact
end Drawing
end Directions.BandGap.Lift.Rank.Wild
