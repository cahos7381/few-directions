/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexSymmetry
public import Critical31.Geometry.CriticalPropagate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Putting a ray of maximum occupancy on the positive real axis. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem affine_critical (h : Critical P) (F : PlaneMap) : Critical (P.image F) := by
  refine ⟨?_,by rw [card_image_of_injective _ F.injective]; exact h.odd,?_⟩
  · intro hh
    apply h.noncol
    obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hh
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨F.symm p,F.symm.linear v,?_⟩
    intro x hx
    obtain ⟨t,he⟩ := hv (F x) (mem_image_of_mem _ hx)
    have ht := congrArg F.symm he
    rw [F.symm_apply_apply,F.symm.map_vadd,map_smul] at ht
    exact ⟨_,ht⟩
  rw [card_image_of_injective _ F.injective,card_lines_affine]
  exact h.count

theorem image_ray (F : PlaneMap) (P : Finset ℂ) (o v : ℂ) :
    rayPts (P.image F) (F o) (F.linear v) = (rayPts P o v).image F := by
  ext z
  rw [mem_rayPts]
  constructor
  · rintro ⟨hz,t,ht,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨x,mem_rayPts.mpr ⟨hx,t,ht,?_⟩,rfl⟩
    rw [←sub_eq_iff_eq_add',←F.linear.injective.eq_iff,←affine_sub,map_smul]
    exact sub_eq_iff_eq_add'.mpr he
  intro hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,t,ht,he⟩ := mem_rayPts.mp hx
  refine ⟨mem_image_of_mem _ hx,t,ht,?_⟩
  rw [←sub_eq_iff_eq_add',affine_sub,he,add_sub_cancel_left,map_smul]

theorem image_ray_card (F : PlaneMap) (P : Finset ℂ) (o v : ℂ) :
    (rayPts (P.image F) (F o) (F.linear v)).card = (rayPts P o v).card := by
  rw [image_ray,card_image_of_injective _ F.injective]

structure Largest (P : Finset ℂ) (o v : ℂ) : Prop where
  large : 10000 ≤ (rayPts P o v).card
  max : ∀ w : ℂ, (rayPts P o w).card ≤ (rayPts P o v).card

theorem Largest.ne_zero (h : Largest P o v) : v ≠ 0 := by
  rintro rfl
  have he : rayPts P o 0 ⊆ {o} := by
    intro x hx
    obtain ⟨_,t,_,rfl⟩ := mem_rayPts.mp hx
    simp
  have hh := card_le_card he
  rw [card_singleton] at hh
  have := h.large
  omega

theorem Largest.image (h : Largest P o v) (F : PlaneMap) :
    Largest (P.image F) (F o) (F.linear v) := by
  refine ⟨by rw [image_ray_card]; exact h.large,?_⟩
  intro w
  obtain ⟨z,rfl⟩ := F.linear.surjective w
  rw [image_ray_card,image_ray_card]
  exact h.max z

theorem largest_exists (hv : 10000 ≤ (rayPts P o v).card) : ∃ u, Largest P o u := by
  let L := fun (n : ℕ) => ∃ u, (rayPts P o u).card = n
  have small (w : ℂ) : (rayPts P o w).card ≤ P.card := card_filter_le ..
  have h (w : ℂ) : L (rayPts P o w).card := ⟨w,rfl⟩
  obtain ⟨u,hu⟩ := Nat.findGreatest_spec (P:=L) (small v) (h v)
  exact ⟨u,hv.trans ((Nat.le_findGreatest (P:=L) (small v) (h v)).trans hu.ge),
    fun w => (Nat.le_findGreatest (P:=L) (small w) (h w)).trans hu.ge⟩

theorem first_frame (hv : 10000 ≤ (rayPts P o v).card) :
    ∃ F : PlaneMap, F o = 0 ∧ Largest (P.image F) 0 1 := by
  obtain ⟨u,hu⟩ := largest_exists hv
  have he : u.re*u.re - -u.im*u.im ≠ 0 := by
    have h₁ := normSq_pos.mpr hu.ne_zero
    rw [normSq_apply] at h₁
    linarith
  let L := changeAxes u.re (-u.im) u.im u.re o.re o.im he
  have h₀ : L.symm o = 0 := L.symm_apply_eq.mpr (by apply Complex.ext <;> simp [L])
  have h₁ : L.symm.linear u = 1 := by
    rw [AffineEquiv.linear_symm]
    apply L.linear.symm_apply_eq.mpr
    rw [←sub_zero (1:ℂ),←affine_sub]
    apply Complex.ext <;> simp [L]
  refine ⟨L.symm,h₀,?_⟩
  simpa only [h₀,h₁] using hu.image L.symm

end Directions.Critical
