/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Radii and directions in coordinates centred at zero. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def radii (P : Finset ℂ) (v : ℂ) :=
  (rayPts P 0 v).image fun z => (z/v).re

def spoke (t : ℝ) : ℂ := ⟨t,1⟩

def angle (z : ℂ) : ℝ := z.re/z.im

def spokes (P : Finset ℂ) := (P.filter (fun z => z.im ≠ 0)).image angle

theorem spoke_ne (t : ℝ) : spoke t ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Complex.im h)

theorem spoke_angle (hz : z.im ≠ 0) : z.im • spoke (angle z) = z := by
  apply Complex.ext
  · simpa [spoke,angle] using mul_div_cancel₀ z.re hz
  simp [spoke]

theorem project_smul (hv : v ≠ 0) (t : ℝ) : ((t • v)/v).re = t := by
  rw [Complex.real_smul,mul_div_cancel_right₀ _ hv,ofReal_re]

theorem mem_radii (hv : v ≠ 0) : t ∈ radii P v ↔ 0 < t ∧ t • v ∈ P := by
  constructor
  · intro ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,s,hs,he⟩ := mem_rayPts.mp hz
    rw [zero_add] at he
    rw [he,project_smul hv]
    exact ⟨hs,he ▸ hz⟩
  rintro ⟨ht,hh⟩
  exact mem_image.mpr ⟨_,mem_rayPts.mpr ⟨hh,t,ht,(zero_add _).symm⟩,project_smul hv t⟩

theorem radii_card (P : Finset ℂ) (hv : v ≠ 0) :
    (radii P v).card = (rayPts P 0 v).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  obtain ⟨_,s,_,hs⟩ := mem_rayPts.mp hx
  obtain ⟨_,t,_,ht⟩ := mem_rayPts.mp hy
  rw [zero_add] at hs ht
  change (x/v).re = (y/v).re at he
  rw [hs,ht,project_smul hv,project_smul hv] at he
  rw [hs,ht,he]

theorem radii_balance (ho : Balanced P 0) (hv : v ≠ 0) :
    (radii P (-v)).card = (radii P v).card := by
  rw [radii_card P (neg_ne_zero.mpr hv),radii_card P hv,ho.opposite _ hv]

theorem radii_mem (hv : v ≠ 0) (hx : x ∈ radii P v) : x • v ∈ P :=
  ((mem_radii hv).mp hx).2

theorem radii_pos (hv : v ≠ 0) (hx : x ∈ radii P v) : 0 < x :=
  ((mem_radii hv).mp hx).1

theorem mem_spokes (hz : z ∈ P) (hne : z.im ≠ 0) : angle z ∈ spokes P :=
  mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hne⟩,rfl⟩

theorem upper_exists (ho : Balanced P 0) (ht : t ∈ spokes P) :
    (radii P (spoke t)).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨hz,hh⟩ := mem_filter.mp hz
  rcases Ne.lt_or_gt hh with hl|hl
  · rw [←card_pos,←radii_balance ho (spoke_ne _),card_pos]
    refine ⟨-z.im,(mem_radii (neg_ne_zero.mpr (spoke_ne _))).mpr ⟨neg_pos.mpr hl,?_⟩⟩
    rw [neg_smul,smul_neg,neg_neg,spoke_angle hh]
    exact hz
  exact ⟨z.im,(mem_radii (spoke_ne _)).mpr ⟨hl,(spoke_angle hh).symm ▸ hz⟩⟩

theorem spokes_exist (h : Critical P) (ho : Balanced P 0) : (spokes P).Nonempty := by
  obtain ⟨z,hz⟩ := Occupancy.off_line h.noncol ho.mem (show (0:ℂ) ≠ 1 by simp)
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  exact ⟨_,mem_spokes hz (by simpa [turn,det] using ht)⟩

structure Normalized (P : Finset ℂ) : Prop where
  crit : Critical P
  bal : Balanced P 0
  max : Largest P 0 1
  first : I ∈ P
  sorted : ∀ t ∈ spokes P, 0 ≤ t

theorem Normalized.zero (h : Normalized P) : (0:ℝ) ∈ spokes P := by
  simpa [angle] using mem_spokes h.first (by simp)

theorem Normalized.initial (h : Normalized P) : value (spokes P) 0 = 0 := by
  have he : idx (spokes P) 0 = 0 :=
    card_filter_eq_zero_iff.mpr (fun t ht => (h.sorted t ht).not_gt)
  exact he ▸ idx_value h.zero

end Directions.Critical
