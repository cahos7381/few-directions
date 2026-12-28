module

public import Directions.NearMinimum.WireCut

/-!
# Projection orders at all cuts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w h g b₀ s e N M K : ℕ}

def level (r : ℝ) (x : ℂ) := x.im-r*x.re

theorem precedes_right {r : ℝ} (h : x.re<y.re)
    (hs : (tick P x y < i ↔ slope x y < r) ∧ (i≤tick P x y ↔ r < slope x y)) :
    (precedes P i x y ↔ level r x < level r y) ∧
    (precedes P i y x ↔ level r y < level r x) := by
  rw [slope_eq h,div_lt_iff₀ (sub_pos.mpr h),lt_div_iff₀ (sub_pos.mpr h)] at hs
  simp only [precedes,h,h.not_gt,tick_symm P y x,true_and,false_and,or_false,false_or,hs.1,hs.2]
  unfold level
  constructor <;> constructor <;> intro <;> linarith


namespace Regular
variable (hP : Regular P)
include hP

theorem re_ne (hx : x∈P) (hy : y∈P) (hne : x≠y) : x.re≠y.re := fun e => hne (hP.sep hx hy e)

theorem ordered (i : ℕ) :
    ∃ r, ∀ x∈P, ∀ y∈P, precedes P i x y ↔ level r x < level r y := by
  obtain ⟨r,hr⟩ := cut (slopeSet P) i
  refine ⟨r,fun x hx y hy => ?_⟩
  rcases eq_or_ne x y with rfl|hne
  · simp [precedes_irrefl]
  rcases lt_or_gt_of_ne (hP.re_ne hx hy hne) with h|h
  · exact (precedes_right h (hr _ (slope_mem hx hy h))).1
  exact (precedes_right h (hr _ (slope_mem hy hx h))).2

theorem earlier (hx : x∈P) (hy : y∈P) (he : precedes P i x y) :
    place P i x < place P i y := by
  obtain ⟨r,hr⟩ := hP.ordered i
  unfold place
  apply Int.ofNat_lt.mpr
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,(hr z hz y hy).mpr (((hr _ hz _ hx).mp hzx).trans ((hr _ hx _ hy).mp he))⟩
  intro hs
  exact precedes_irrefl P i x (mem_filter.mp (hs (mem_filter.mpr ⟨hx,he⟩))).2

theorem place_inj (i : ℕ) : Set.InjOn (place P i) ↑P := by
  intro x hx y hy he
  by_contra hne
  have h : precedes P i x y ∨ precedes P i y x := by
    unfold precedes
    rw [tick_symm P y x]
    rcases lt_or_gt_of_ne (hP.re_ne hx hy hne) with h|h <;>
      rcases lt_or_ge (tick P x y) i with ht|ht <;> tauto
  rcases h with h|h
  · exact (hP.earlier hx hy h).ne he
  exact (hP.earlier hy hx h).ne he.symm

theorem tick_lt (hx : x∈P) (hy : y∈P) (hne : x≠y) :
    tick P x y < (slopeSet P).card := by
  rcases lt_or_gt_of_ne (hP.re_ne hx hy hne) with h|h
  · exact rank_lt (slope_mem hx hy h)
  rw [tick_symm]
  exact rank_lt (slope_mem hy hx h)

end Regular

end Wiring

end Directions
