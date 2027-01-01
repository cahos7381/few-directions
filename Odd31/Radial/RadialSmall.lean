/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialArms

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! Comparison of the quartic values on the one or two unpaired
axes and on the two distinct horizontal radii of the spike. -/

open ShortAsym Complex

variable {S : Finset ℂ} {t : ℝ}

theorem single_tier (h : NoOpp S) (ht : 1<t) (hc : orbitCount (arms t S) = 3) :
    Separates (arms t S) := by
  rw [h.orbit_count ht] at hc
  have he : (S.image (pointOrbit (arms t S))).card = 1 := by omega
  apply arm_reduce h ht
  intro x hx y hy _
  exact card_le_one_iff.mp he.le (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem tier_bound (h : NoOpp S) (ht : 1<t)
    (hc : orbitCount (arms t S) ≤ 2 * (S.image (area S 0)).card + 1) : Separates (arms t S) := by
  have hp := zero_lt_one.trans ht
  let f := pointOrbit (arms t S)
  let W := S.image f
  let g (A : Set ℂ) := if hm : A ∈ W then area S 0 (mem_image.mp hm).choose else 0
  have hg (x : ℂ) (hx : x∈S) : g (f x) = area S 0 x := by
    have hm : f x ∈ W := mem_image_of_mem _ hx
    simp only [g,dite_eq_left hm]
    obtain ⟨hy,he⟩ := (mem_image.mp hm).choose_spec
    have hu := (from_orbit (h.balanced hp)
      (mem_arms.mpr (Or.inr (Or.inl hy))) he).2
    rw [arm_area h hp,arm_area h hp] at hu
    exact mul_left_cancel₀ (by positivity : (1:ℝ)+t^4≠0) hu
  have hw : W.image g = S.image (area S 0) := by
    unfold W
    rw [image_image]
    exact image_congr (fun x hx => hg x hx)
  rw [h.orbit_count ht,←hw] at hc
  change 2*W.card+1 ≤ _ at hc
  have hi : Set.InjOn g W := injOn_of_card_image_eq (le_antisymm card_image_le (by omega))
  apply arm_reduce h ht
  intro x hx y hy he
  exact hi (mem_image_of_mem f hx) (mem_image_of_mem f hy)
    ((hg x hx).trans (he.trans (hg y hy).symm))

theorem triangle_gold : Separates (triangle g) := by
  apply tier_bound (tri_good g_pos) g_pos
  have h₁ : area (tri g) 0 1 = 1+(g-1)^4 := by
    simp only [area,sub_zero,tri]
    rw [sum_insert,sum_insert,sum_singleton]
    · norm_num [det]
    · simp [Complex.ext_iff]
    norm_num [Complex.ext_iff]
  have h₂ : area (tri g) 0 (-I) = 2 := by
    simp only [area,sub_zero,tri]
    rw [sum_insert,sum_insert,sum_singleton]
    · norm_num [det]
    · simp [Complex.ext_iff]
    norm_num [Complex.ext_iff]
  have hl := pow_lt_pow_left₀ (by linarith [golden.2.1] : g-1<1)
    (sub_nonneg.mpr g_pos.le) (by decide : 4≠0)
  have hu : 1+(g-1)^4 ≠ 2 := by norm_num at hl;linarith
  have he : ({1+(g-1)^4,2} : Finset ℝ) ⊆ (tri g).image (area (tri g) 0) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_image.mpr ⟨1,by simp [tri],h₁⟩
    rw [mem_singleton] at ha
    exact mem_image.mpr ⟨-I,by simp [tri],h₂.trans ha.symm⟩
  have hh := card_le_card he
  rw [card_pair hu] at hh
  rw [show orbitCount (arms g (tri g))=5 from kite_orbits]
  omega

theorem tri_fano : Separates (triangle 2) :=
  single_tier (tri_good (by norm_num : (1:ℝ)<2)) (by norm_num) fano_orbits

theorem star : Separates (pentagram g) :=
  single_tier (pent_good g_pos) (by linarith [g_pos] : (1:ℝ)<g+1) pent_orbits

end Radial

end Directions.Critical
