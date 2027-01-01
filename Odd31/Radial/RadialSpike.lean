/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialSmall

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

open ShortAsym Complex

theorem thorn_sum (x : ℂ) :
    area (thorn r) 0 x = det x 1 ^ 4 + (det x (-I) ^ 4 +
      (det x (I - r • (1:ℂ)) ^ 4 + det x ((r+2) • (1:ℂ)) ^ 4)) := by
  simp only [area,sub_zero,thorn]
  rw [sum_insert,sum_insert,sum_insert,sum_singleton]
  all_goals simp [Complex.ext_iff]
  all_goals repeat' first | intro h | linarith [r_pos]

theorem thorn_radial : Separates (spike r) := by
  apply tier_bound (thorn_good r_pos) r_pos
  let a := 1 + r^4 + (r+2)^4
  let b := 2*(r+2)^4
  have h₁ : area (thorn r) 0 1 = 2 := by rw [thorn_sum]; norm_num [det]
  have h₂ : area (thorn r) 0 (-I) = a := by rw [thorn_sum]; norm_num [det,a];ring
  have h₃ : area (thorn r) 0 ((r+2) • (1:ℂ)) = b := by rw [area_smul,h₁];unfold b;ring
  have hp : 0 < r := zero_lt_one.trans r_pos
  have he : 2 < a := by
    have hl := one_le_pow₀ (n:=4) r_pos.le
    have hu : 0 < (r+2)^4 := by positivity
    unfold a
    linarith
  have hf : a < b := by
    unfold a b
    linarith [pow_pos hp 2,pow_pos hp 3]
  have hs : ({2,a,b} : Finset ℝ) ⊆ (thorn r).image (area (thorn r) 0) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem_image.mpr ⟨1,by simp [thorn],h₁⟩
    · exact mem_image.mpr ⟨-I,by simp [thorn],h₂⟩
    exact mem_image.mpr ⟨(r+2) • (1:ℂ),by simp [thorn],h₃⟩
  have hm := card_le_card hs
  rw [card_insert_of_notMem (by simp [he.ne,(he.trans hf).ne] : (2:ℝ) ∉ ({a,b}:Finset ℝ)),
    card_pair hf.ne] at hm
  rw [show orbitCount (arms r (thorn r))=7 from spike_orbits]
  omega

end Radial

end Directions.Critical
