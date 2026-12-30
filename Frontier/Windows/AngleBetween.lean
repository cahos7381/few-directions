/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePersistent

/-!
# Convex ratios need only the residence of the outer endpoints
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {α : ℝ}

def together (P : Finset ℂ) (S : ℕ) (x u : ℂ) :=
  ((range (lines P).card).filter fun j => |place P j u-place P j x| ≤ (S:ℤ)).card

theorem rank_between (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hu : u ∈ P)
    (ha : 0 < α) (hb : α < 1)
    (hz : Rich.combine (1-α) α (x,u) ∈ P) (j : ℕ) :
    |place P j (Rich.combine (1-α) α (x,u)) - place P j x| ≤
      |place P j u - place P j x| := by
  obtain ⟨r,hr⟩ := Ungar.sep.ordered hc.sep j
  have he {y z} (hy : y ∈ P) (hz : z ∈ P) :
      place P j y < place P j z ↔ level r y < level r z :=
    (SpanCount.order hc hy hz).trans (hr _ hy _ hz)
  have hp : level r (Rich.combine (1-α) α (x,u)) = (1-α)*level r x+α*level r u := by
    simp only [Rich.combine,level,Complex.add_im,Complex.add_re,Complex.smul_re,Complex.smul_im,
      smul_eq_mul]
    ring
  rcases le_total (level r x) (level r u) with ht|ht
  · have h₁ := le_of_not_gt ((he hz hx).not.mpr (not_lt.mpr
      (by rw [hp];nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ht)])))
    have h₂ := le_of_not_gt ((he hu hz).not.mpr (not_lt.mpr
      (by rw [hp];nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr ht)])))
    rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    omega
  have h₁ := le_of_not_gt ((he hx hz).not.mpr (not_lt.mpr
    (by rw [hp];nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ht)])))
  have h₂ := le_of_not_gt ((he hz hu).not.mpr (not_lt.mpr
    (by rw [hp];nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr ht)])))
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₁))]
  omega

theorem visits_eq (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hu : u ∈ P)
    (ha : 0 < α) (hb : α < 1) (hz : Rich.combine (1-α) α (x,u) ∈ P) (S : ℕ) :
    visits P S α (x,u) = together P S x u := by
  unfold visits together
  congr 1
  apply filter_congr
  intro j _
  exact ⟨fun h => h.1,fun h => ⟨h,(rank_between hc hx hu ha hb hz _).trans h⟩⟩

theorem persistent_mem (hc : Rank.Projection.Clean P) (h : (x,y) ∈ P.offDiag) (hu : u ∈ P)
    (hxu : x ≠ u) (ha : 0 < α) (hb : α < 1) (hz : Rich.combine (1-α) α (x,u) ∈ P)
    (ho : length P (x,u) y*S ≤ C*together P S x u) :
    (x,y) ∈ persistent P S C α := by
  refine mem_filter.mpr ⟨h,u,hu,hxu,hz,?_⟩
  simpa only [visits_eq hc (mem_offDiag.mp h).1 hu ha hb hz] using ho

end Directions.BandGap.Lift.Angles
