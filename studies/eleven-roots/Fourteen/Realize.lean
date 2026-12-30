/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Classify
public import Fourteen.Layers

/-!
# Necessary radius and order for eleven or more endpoints of a real pole
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen

open Complex _root_.Fourteen.Torsion Chord Polar
open scoped ComplexConjugate
variable {p q x y s t : ℂ} {h m : ℕ} {U : Finset ℂ}

theorem rotate_ends {u : ℂ} (hh : 0 < h) (ho : ‖p‖ ≠ 1) (hu : u ∈ roots h) :
    (ends h p).card ≤ (ends h (u*p)).card := by
  have hn := roots_unit hh hu
  have hq : ‖u*p‖ ≠ 1 := by rw [norm_mul,hn,one_mul]; exact ho
  apply card_le_card_of_injOn (u*·) _ (mul_right_injective₀ (unit_ne hn)).injOn
  intro x hx
  obtain ⟨hr,hy⟩ := mem_filter.mp hx
  have ht := Solo.rotate_through hn (through_partner (roots_unit hh hr) ho)
  have hr' := mul_mem_roots hh hu hr
  rw [mem_coe,ends,mem_filter,ht.partner_eq (roots_unit hh hr') hq]
  exact ⟨hr',mul_mem_roots hh hu hy⟩

theorem radii_large (hh : 0 < h) (hr : conj p = p) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hc : 11 ≤ (ends h p).card) :
    30 ∣ h ∧ Golden p ∨ 60 ∣ h ∧ Secondary p := by
  obtain ⟨m,⟨hd,hg⟩|⟨hd,hg⟩⟩ := layers hh hr hp ho hc
  · obtain ⟨hm,he⟩ := hg.golden
    exact Or.inl ⟨dvd_trans (show 2*15 ∣ 2*m from Nat.mul_dvd_mul_left _ hm) hd,he⟩
  obtain ⟨hm,he⟩ := hg.secondary
  exact Or.inr ⟨dvd_trans (show 4*15 ∣ 4*m from Nat.mul_dvd_mul_left _ hm) hd,he⟩

theorem radii (hh : 0 < h) (hr : conj p = p) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hc : (ends h p).card = 14) :
    30 ∣ h ∧ Golden p ∨ 60 ∣ h ∧ Secondary p :=
  radii_large hh hr hp ho (by omega)

theorem ends_fourteen {h : ℕ} {p : ℂ} (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hc : (ends h p).card = 14) :
    ∃ u ∈ roots h, ∃ r : ℂ, p = u*r ∧ conj r = r ∧
      (30 ∣ h ∧ Golden r ∨ 60 ∣ h ∧ Secondary r) := by
  have hn : ¬ ends h p ⊆ hits h p := by
    intro he
    have := (card_le_card he).trans (twelve hh hp ho)
    omega
  obtain ⟨u,hu,hv⟩ := not_subset.mp hn
  obtain ⟨hr,hy⟩ := mem_filter.mp hu
  have he : partner p u = -u := by
    by_contra h
    exact hv (mem_hits.mpr ⟨hr,hy,h⟩)
  have hu' := roots_unit hh hr
  have hz := unit_ne hu'
  have hi : u⁻¹ ∈ roots h := by rw [mem_roots hh,inv_pow,(mem_roots hh).mp hr,inv_one]
  have ht := Solo.rotate_through (roots_unit hh hi) (through_partner hu' ho)
  rw [Through,he,mul_neg,inv_mul_cancel₀ hz] at ht
  have hg : conj (u⁻¹*p) = u⁻¹*p := by linear_combination -ht
  have hq : ‖u⁻¹*p‖ ≠ 1 := by rw [norm_mul,norm_inv,hu',inv_one,one_mul]; exact ho
  have hq' := mul_ne_zero (inv_ne_zero hz) hp
  have hs := rotate_ends hh ho hi
  have hl := all_bound hh hq' hq
  refine ⟨u,hr,u⁻¹*p,(mul_inv_cancel_left₀ hz p).symm,hg,radii hh hg hq' hq ?_⟩
  exact le_antisymm hl (hc ▸ hs)

end Fourteen
