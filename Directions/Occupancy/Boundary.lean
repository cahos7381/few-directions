module

public import Directions.Occupancy.Main
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Matching the ordinary formulation "exactly one interior point"

In general position a point on the boundary of a full-dimensional hull
is an extreme point. Take a supporting functional and break ties by the
second coordinate. On a supporting line there is at most one other point.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P : Finset ℂ} {p : ℂ}

theorem weighted_max {r s x y a : ℝ} (hr : 0 < r) (hs : 0 < s) (hw : r + s = 1)
    (hx : x ≤ a) (hy : y ≤ a) :
    r * x + s * y ≤ a ∧ (r * x + s * y = a → x = a ∧ y = a) := by
  have ha : r * a + s * a = a := by rw [← add_mul, hw, one_mul]
  refine ⟨(add_le_add (mul_le_mul_of_nonneg_left hx hr.le)
    (mul_le_mul_of_nonneg_left hy hs.le)).trans_eq ha, fun he => ?_⟩
  constructor
  · exact hx.eq_or_lt.resolve_right (fun h => by
      linarith [mul_lt_mul_of_pos_left h hr, mul_le_mul_of_nonneg_left hy hs.le])
  · exact hy.eq_or_lt.resolve_right (fun h => by
      linarith [mul_lt_mul_of_pos_left h hs, mul_le_mul_of_nonneg_left hx hr.le])

def lexRegion (p : ℂ) := {z : ℂ | z.re ≤ p.re ∧ (z.re = p.re → z.im ≤ p.im)}

theorem lex_convex (p : ℂ) : Convex ℝ (lexRegion p) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb he
  have hl := weighted_max ha hb he hx.1 hy.1
  simp only [lexRegion, Set.mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  exact ⟨hl.1, fun h => (weighted_max ha hb he (hx.2 (hl.2 h).1) (hy.2 (hl.2 h).2)).1⟩

theorem vertex_lex (hp : p ∈ P) (hm : ∀ t ∈ P, t.re ≤ p.re)
    (ht : ∀ t ∈ P, t.re = p.re → t.im ≤ p.im) : Vertex P p := by
  have hs : convexHull ℝ (P : Set ℂ) ⊆ lexRegion p :=
    convexHull_min (fun _ hx => ⟨hm _ hx, ht _ hx⟩) (lex_convex _)
  refine ⟨subset_convexHull ℝ _ hp, ?_⟩
  intro x hx y hy hs'
  obtain ⟨a, b, ha, hb, he, hz⟩ := hs'
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul] at h1 h2
  have hxy := (weighted_max ha hb he (hs hx).1 (hs hy).1).2 h1
  exact Complex.ext hxy.1
    ((weighted_max ha hb he ((hs hx).2 hxy.1) ((hs hy).2 hxy.2)).2 h2).1

theorem General.vertex_max (hg : General P) (hp : p ∈ P)
    (hm : ∀ t ∈ P, t.re ≤ p.re) : Vertex P p := by
  by_cases ht : ∀ t ∈ P, t.re = p.re → t.im ≤ p.im
  · exact vertex_lex hp hm ht
  push Not at ht
  obtain ⟨u, hu, hur, hui⟩ := ht
  have hbot : ∀ t ∈ P, t.re = p.re → p.im ≤ t.im := by
    intro t ht htr
    by_contra! hti
    apply hg.turn_ne ht hp hu (ne_of_apply_ne _ hti.ne)
      (ne_of_apply_ne _ (hti.trans hui).ne) (ne_of_apply_ne _ hui.ne)
    simp [turn, det, hur, htr]
  apply (vertex_iff flipY).mp
  apply vertex_lex (mem_image_of_mem _ hp)
  · intro x hx
    obtain ⟨t, h, rfl⟩ := mem_image.mp hx
    simpa using hm _ h
  · intro x hx he
    obtain ⟨t, h, rfl⟩ := mem_image.mp hx
    simp only [flipY_re] at he
    simpa [flipY] using hbot t h he

theorem General.vertex_of_not_interior (hg : General P) (hp : p ∈ P)
    (hn : p ∉ interior (convexHull ℝ (P : Set ℂ)))
    (hi : (interior (convexHull ℝ (P : Set ℂ))).Nonempty) :
    Vertex P p := by
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ _) hn hi
  have he (t : ℂ) : f t = f 1 * t.re + f I * t.im := by
    have hx : t.re • (1 : ℂ) + t.im • I = t := by
      simp only [real_smul, mul_one, re_add_im]
    have ha := congrArg f hx
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm t.re, mul_comm t.im] at ha
    exact ha.symm
  have hdet : f 1 * f 1 - f I * -f I ≠ 0 := by
    intro hz
    apply hf
    have h1 : f 1 = 0 := by nlinarith [sq_nonneg (f I)]
    have h2 : f I = 0 := by nlinarith
    ext t
    rw [he, h1, h2]
    simp
  let F := changeAxes (f 1) (f I) (-f I) (f 1) 0 0 hdet
  apply (vertex_iff F).mp
  apply (hg.image_affine F).vertex_max (mem_image_of_mem _ hp)
  intro t ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  simp only [F, changeAxes_re, add_zero, ← he]
  exact hmax _ (subset_convexHull ℝ _ hu)

/-- Exactly one point of P is in the (ambient, real) interior of its convex hull. -/
def UniqueInterior (P : Finset ℂ) (p : ℂ) : Prop :=
  p ∈ P ∧ p ∈ interior (convexHull ℝ (P : Set ℂ)) ∧
    ∀ x ∈ P, x ∈ interior (convexHull ℝ (P : Set ℂ)) → x = p

theorem single_iff_unique (hg : General P) : SingleInterior P p ↔ UniqueInterior P p := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun x hx hxi => ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hxi (h.vertex hx hn)
  · rintro ⟨hp, hi, he⟩
    refine ⟨hp, hi, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hn : x ≠ p := by
        rintro rfl
        exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hx
      exact mem_erase.mpr ⟨hn, extremePoints_convexHull_subset hx⟩
    · intro x hx
      obtain ⟨hne, hm⟩ := mem_erase.mp hx
      exact hg.vertex_of_not_interior hm (fun h => hne (he _ hm h)) ⟨_, hi⟩

end Directions
