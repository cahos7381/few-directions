module

public import Directions.Conic.WireRoutes

/-!
# Projection at the exact slope of a swap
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
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


def tilt (P : Finset ℂ) (i : ℕ) :=
  if h : ∃ x, x∈slopeSet P ∧ rank (slopeSet P) x=i then h.choose else 0

theorem Edge.tilt_eq (h : Edge P i p q) : tilt P i = slope p q := by
  have he : ∃ x, x∈slopeSet P ∧ rank (slopeSet P) x=i := ⟨_,h.mem,h.at_tick⟩
  rw [tilt,dite_eq_left he]
  exact rank_inj _ he.choose_spec.1 h.mem (he.choose_spec.2.trans h.at_tick.symm)

theorem Edge.tick_lt (h : Edge P i p q) (h' : Edge P j x y) (hi : i<j) :
    slope p q<slope x y := by
  by_contra! he
  rw [←h.at_tick,←h'.at_tick] at hi
  exact hi.not_ge (rank_mono (slopeSet P) he)

theorem level_lt_right {r : ℝ} (h : x.re<y.re) :
    (level r x < level r y ↔ r < slope x y) ∧
    (level r y < level r x ↔ slope x y < r) := by
  rw [slope_eq h,div_lt_iff₀ (sub_pos.mpr h),lt_div_iff₀ (sub_pos.mpr h)]
  unfold level
  constructor <;> constructor <;> intro <;> linarith

namespace Regular
variable (hP : Regular P)
include hP

theorem between (h : Edge P i p q) (hx : x∈P) (hy : y∈P)
    (hl : level (tilt P i) x < level (tilt P i) y) :
    place P i x < place P i y := by
  apply hP.earlier hx hy
  have hn : x≠y := fun e => (lt_irrefl _ (e ▸ hl))
  rw [h.tilt_eq] at hl
  rcases lt_or_gt_of_ne (hP.re_ne hx hy hn) with he|he
  · left
    exact ⟨he,h.at_tick ▸ rank_mono (slopeSet P) ((level_lt_right he).1.mp hl).le⟩
  right
  have hs := (level_lt_right he).2.mp hl
  rw [tick_symm]
  refine ⟨he,?_⟩
  have hy' : Edge P (tick P y x) y x := ⟨hy,hx,hn.symm,rfl⟩
  rcases lt_trichotomy (tick P y x) i with hi|hi|hi
  · exact hi
  · exact (hs.ne (hy'.same (hi.symm ▸ h))).elim
  exact (hs.not_gt (h.tick_lt hy' hi)).elim

theorem equal_level (h : Edge P i p q) : level (tilt P i) p=level (tilt P i) q := by
  rcases lt_or_gt_of_ne (hP.re_ne h.fst h.snd h.ne) with he|he
  · rw [h.tilt_eq]
    exact le_antisymm
      (le_of_not_gt fun ht => (lt_irrefl _ ((level_lt_right he).2.mp ht)))
      (le_of_not_gt fun ht => (lt_irrefl _ ((level_lt_right he).1.mp ht)))
  rw [h.flip.tilt_eq]
  exact le_antisymm
    (le_of_not_gt fun ht => (lt_irrefl _ ((level_lt_right he).1.mp ht)))
    (le_of_not_gt fun ht => (lt_irrefl _ ((level_lt_right he).2.mp ht)))

theorem apart (h : Edge P i p q) (hx : x∈P) (hp : x≠p) (hq : x≠q) :
    level (tilt P i) x ≠ level (tilt P i) p := by
  intro he
  have hs : slope p x=tilt P i := by
    rcases lt_or_gt_of_ne (hP.re_ne hx h.fst hp) with hr|hr
    · rw [slope_symm]
      exact le_antisymm
        (le_of_not_gt fun hh => he.not_lt ((level_lt_right hr).1.mpr hh))
        (le_of_not_gt fun hh => he.not_gt ((level_lt_right hr).2.mpr hh))
    exact le_antisymm
      (le_of_not_gt fun hh => he.not_gt ((level_lt_right hr).1.mpr hh))
      (le_of_not_gt fun hh => he.not_lt ((level_lt_right hr).2.mpr hh))
  exact hq (hP.unique ⟨h.fst,hx,hp.symm,by rw [tick,hs,h.tilt_eq];exact h.at_tick⟩ h)

end Regular

end Wiring

end Directions
