module

public import Directions.NearMinimum.Solo
public import Directions.NearMinimum.ApexRigid

/-!
# Affine normal forms for one pole

Normalise the first contact to 1. With an intact regular polygon,
the number of hidden vertices then determines the whole configuration.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Twin Chord Apex

variable {h r k n : ℕ} {p x t : ℂ} {A P : Finset ℂ}

theorem root_rotation_image (hh : 0 < h) (hx : x ∈ roots h) (hx0 : x ≠ 0) :
    (roots h).image (multiplyBy x hx0) = roots h := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun y hy => mul_mem_roots hh hx hy
  rw [card_image_of_injective _ (multiplyBy x hx0).injective]

namespace Solo

def plain (n k : ℕ) := config (n-1) (pole (n-1) (k+1))

theorem rotate (hh : 0 < h) (hx : x ∈ roots h) (hx0 : x ≠ 0) (p : ℂ) :
    (config h p).image (multiplyBy x hx0) = config h (x*p) := by
  rw [config,config,image_insert,root_rotation_image hh hx hx0,multiplyBy_apply]

theorem Valid.normal (v : Valid h p) :
    ∃ r, Short h r ∧ Valid h (pole h r) ∧
      ∃ F : PlaneMap, (config h p).image F = config h (pole h r) := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  obtain ⟨r,a,x,hx,h₁,h₂⟩ := ordered_contacts v.pos ht hu hn ht' hu'
  have hx0 := unit_ne (roots_unit v.pos hx)
  let F := multiplyBy x⁻¹ (inv_ne_zero hx0)
  have he : (config h p).image F = config h (pole h r) := by
    rw [rotate v.pos (inv_mem_roots v.pos hx) (inv_ne_zero hx0),pole_identified a hx0 h₁ h₂,
      inv_mul_cancel_left₀ hx0]
  have hg := v.general.image_affine F
  rw [he] at hg
  exact ⟨r,a,⟨v.size,a.radius.ne',hg,a.contacts⟩,F,he⟩

theorem Valid.canonical (v : Valid h p) (hc : (config h p).card = n)
    (hk : (innerPoints (config h p)).card = k) :
    affineClass (config h p) = affineClass (plain n k) := by
  obtain ⟨r,a,v',F,he⟩ := v.normal
  rw [←card_inner_image F,he,v'.inner_eq,a.pieces] at hk
  rw [v.card] at hc
  rw [plain,show n-1 = h by omega,show k+1 = r by have := a.start;omega,←he,affineClass_image]

theorem plain_valid (hn : 4*k+5 < n) (he : Even n ∨ Even k) :
    Valid (n-1) (pole (n-1) (k+1)) := by
  simp only [Nat.even_iff] at he
  exact exists_pole ⟨by omega,by omega⟩ (by simp only [Nat.odd_iff];omega) (by omega)

theorem plain_class (hn : 4*k+5 < n) (he : Even n ∨ Even k) :
    affineClass (plain n k) ∈ multiClasses n k (2*n-4) := by
  have v := plain_valid hn he
  have h := v.direction_count
  have a : Short (n-1) (k+1) := ⟨by omega,by omega⟩
  rw [v.card] at h
  exact ⟨_,v.general,by rw [v.card];omega,by rw [v.inner_eq,a.pieces];omega,by omega,rfl⟩

end Solo

end Directions
