/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Double

/-!
# Two arbitrary cosets including rotations and dilations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion
variable {F : Form} {h k : ℕ} {u v : ℂ}

/-- Write the two cosets as the roots of x^h=u^h and y^k=v^k. -/
def window (F : Form) (u v : ℂ) (h k : ℕ) : Set ℂ :=
  {x | x^h = u^h ∧ ∃ y : ℂ, y^k = v^k ∧ F.Holds x y}

theorem window_eq (hu : u ≠ 0) (hv : v ≠ 0) (hh : 0 < h) (hk : 0 < k) :
    window F u v h k = (((panel (F.scale u v) h k).image (u*·)) : Set ℂ) := by
  ext x
  constructor
  · rintro ⟨hx,y,hy,he⟩
    refine mem_image.mpr ⟨u⁻¹*x,mem_filter.mpr ⟨?_,v⁻¹*y,?_,?_⟩,mul_inv_cancel_left₀ hu x⟩
    · rw [mem_roots hh,mul_pow,inv_pow,hx,inv_mul_cancel₀ (pow_ne_zero _ hu)]
    · rw [mem_roots hk,mul_pow,inv_pow,hy,inv_mul_cancel₀ (pow_ne_zero _ hv)]
    rwa [Form.scale_iff,mul_inv_cancel_left₀ hu,mul_inv_cancel_left₀ hv]
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hx,t,ht,he⟩ := mem_filter.mp hz
  exact ⟨by rw [mul_pow,(mem_roots hh).mp hx,mul_one],v*t,
    by rw [mul_pow,(mem_roots hk).mp ht,mul_one],Form.scale_iff.mp he⟩

theorem window_card (hu : u ≠ 0) (hv : v ≠ 0) (hh : 0 < h) (hk : 0 < k) :
    (window F u v h k).ncard = (panel (F.scale u v) h k).card := by
  rw [window_eq hu hv hh hk,Set.ncard_coe_finset,
    card_image_of_injective _ (mul_right_injective₀ hu)]

theorem coset_eleven (hf : F.Proper) (hg : F.Mixed)
    (hu : u ≠ 0) (hv : v ≠ 0) (hh : 0 < h) (hk : 0 < k)
    (hc : 11 ≤ (window F u v h k).ncard) :
    30 ∣ h ∧ 30 ∣ k ∧
    ((window F u v h k).ncard = 14 ∨
      ((window F u v h k).ncard = 12 ∧ ¬(60∣h ∧ 60∣k))) ∧
    (window F u v (2*h) (2*k)).ncard = 14 ∧
    window F u v (2*h) (2*k) = (u*·) '' torsion (F.scale u v) := by
  have hp := scale_proper hf hu hv
  have hm := scale_mixed hg hu hv
  rw [window_card hu hv hh hk] at hc ⊢
  obtain ⟨hd,hk',ht,hr,he⟩ := polygon_eleven hp hm hh hk hc
  have hh₁ : 0 < 2*h := by omega
  have hk₁ : 0 < 2*k := by omega
  rw [window_card hu hv hh₁ hk₁,window_eq hu hv hh₁ hk₁,he,coe_image]
  exact ⟨hd,hk',ht,hr,rfl⟩

end Fourteen
