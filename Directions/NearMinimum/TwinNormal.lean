module

public import Directions.NearMinimum.TwinAngle

/-!
# Normal form of the two-pole configuration

Choose the clockwise order of the contacts so their step is short,
and rotate the first contact to 1. The axis cannot pass through a vertex.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Chord Apex

variable {h r : ℕ} {x t u p : ℂ}

theorem ordered_contacts (hh : 0 < h) (ht : t ∈ roots h) (hu : u ∈ roots h)
    (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    ∃ r, Short h r ∧ ∃ x ∈ roots h, Touch p x ∧ Touch p (x*edge h^r) := by
  have ht0 := unit_ne (roots_unit hh ht)
  have hd : u/t ∈ roots h := by rw [div_eq_mul_inv]; exact mul_mem_roots hh hu (inv_mem_roots hh ht)
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨k,hk,hk'⟩ := (edge_root hh).eq_pow_of_pow_eq_one ((mem_roots hh).mp hd)
  have e : t * edge h^k = u := by rw [hk',mul_div_cancel₀ _ ht0]
  have h0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl;rw [pow_zero,mul_one] at e; exact hn e)
  have he : 2*k ≠ h := by
    intro he
    have e' : u^2 = t^2 := by rw [←e,mul_pow,←pow_mul,mul_comm k,he,(edge_root hh).pow_eq_one,mul_one]
    exact ht'.not_opposite hu' hn ((sq_eq_sq_iff_eq_or_eq_neg.mp e'.symm).resolve_left hn)
  by_cases hlt : 2*k < h
  · exact ⟨k,⟨h0,hlt⟩,t,ht,ht',by rwa [e]⟩
  have e' : u * edge h^(h-k) = t := by
    rw [←e,mul_assoc,←pow_add,Nat.add_sub_of_le hk.le,(edge_root hh).pow_eq_one,mul_one]
  exact ⟨h-k,⟨by omega,by omega⟩,u,hu,hu',by rwa [e']⟩

theorem pole_identified (a : Short h r) (hx : x ≠ 0) (h₁ : Touch p x)
    (h₂ : Touch p (x*edge h^r)) : p = x * pole h r := by
  have hn : x ≠ x*edge h^r := fun e => a.different
    (mul_left_cancel₀ hx ((mul_one x).trans e))
  have e := h₁.centre_eq h₂ hn
  have e' := a.first.centre_eq a.last a.different
  apply mul_left_cancel₀ (show x+x*edge h^r ≠ 0 from mt add_eq_zero_iff_eq_neg.mp
    (h₁.not_opposite h₂ hn))
  linear_combination e - x^2*e'

theorem rotate_config (hh : 0 < h) (hx : x ∈ roots h) (hx0 : x ≠ 0) (p : ℂ) :
    (config h p).image (multiplyBy x hx0) = config h (x*p) := by
  have he : (roots h).image (multiplyBy x hx0) = roots h := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun y hy => mul_mem_roots hh hx hy
    rw [card_image_of_injective _ (multiplyBy x hx0).injective]
  rw [config,config,image_insert,image_insert,he,multiplyBy_apply,multiplyBy_apply,mul_neg]

theorem Short.odd (a : Short h r) (v : Valid h (pole h r)) : Odd r := by
  by_contra hn
  obtain ⟨k,e⟩ := Nat.not_odd_iff_even.mp hn
  have hx := edge_pow a.pos k
  have h : (edge h^k)^2 * conj (pole h r) = pole h r := by
    have ha := a.first.axis_eq a.last a.different
    rw [one_mul] at ha
    rwa [←pow_mul,show k*2 = r by omega]
  exact axis_forbidden v.general pos_mem v.off (sub hx) (roots_unit a.pos hx)
    (Or.inr neg_mem) v.nz h

theorem Valid.normal (v : Valid h p) :
    ∃ r, Short h r ∧ Odd r ∧ Valid h (pole h r) ∧
      ∃ F : PlaneMap, (config h p).image F = config h (pole h r) := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  obtain ⟨r,a,x,hx,h₁,h₂⟩ := ordered_contacts v.pos ht hu hn ht' hu'
  have hx0 := unit_ne (roots_unit v.pos hx)
  let F := multiplyBy x⁻¹ (inv_ne_zero hx0)
  have he : (config h p).image F = config h (pole h r) := by
    rw [rotate_config v.pos (inv_mem_roots v.pos hx) (inv_ne_zero hx0),pole_identified a hx0 h₁ h₂,
      inv_mul_cancel_left₀ hx0]
  have hg := v.general.image_affine F
  rw [he] at hg
  have v' : Valid h (pole h r) := ⟨v.size,v.even,a.radius.ne',hg,a.contacts⟩
  exact ⟨r,a,a.odd v',v',F,he⟩

theorem Valid.parameters (v : Valid h p) :
    ∃ r, Short h r ∧ Odd r ∧ (innerPoints (config h p)).card = 2*(r-1) ∧
      affineClass (config h p) = affineClass (config h (pole h r)) := by
  obtain ⟨r,a,ho,v',F,he⟩ := v.normal
  exact ⟨r,a,ho,by rw [←card_inner_image F,he,a.inner v'],by rw [←he,affineClass_image]⟩

theorem Valid.four_dvd (v : Valid h p) : 4 ∣ (innerPoints (config h p)).card := by
  obtain ⟨r,_,⟨i,hi⟩,hc,_⟩ := v.parameters
  exact ⟨i,by omega⟩

end Twin

end Directions
