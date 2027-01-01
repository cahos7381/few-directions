/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenArmFixed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace ShortAsym

variable {S : Finset ℂ} {t c : ℝ}

theorem NoOpp.orbit_zero (h : NoOpp S) (ht : 0 < t) :
    pointOrbit (arms t S) 0 = pointOrbit (arms t S) x ↔ x=0 := by
  refine ⟨?_,fun he => by rw [he]⟩
  intro he
  obtain ⟨F,hF,hx⟩ := pointOrbit_eq.mp he
  exact hx.symm.trans (h.fixed_zero ht hF)

theorem NoOpp.orbit_scale (h : NoOpp S) (ht : 0 < t) (hc : c ≠ 0) :
    pointOrbit (arms t S) (c • x) = pointOrbit (arms t S) (c • y) ↔
    pointOrbit (arms t S) x = pointOrbit (arms t S) y := by
  rw [pointOrbit_eq,pointOrbit_eq]
  apply exists_congr
  intro F
  apply and_congr_right
  intro hF
  rw [fixed_smul (h.fixed_zero ht hF)]
  exact (smul_right_injective ℂ hc).eq_iff

theorem NoOpp.orbit_negative (h : NoOpp S) (ht : 1 < t) (hx : x ∈ S) (hy : y ∈ S) :
    pointOrbit (arms t S) x ≠ pointOrbit (arms t S) ((-t) • y) := by
  intro he
  obtain ⟨F,hF,hx'⟩ := pointOrbit_eq.mp he
  exact h _ hy _ (neg_neg_of_pos (zero_lt_one.trans ht)) (hx' ▸ h.preserve ht hF hx)

theorem NoOpp.orbit_count (h : NoOpp S) (ht : 1 < t) :
    orbitCount (arms t S) = 2*(S.image (pointOrbit (arms t S))).card+1 := by
  let f := pointOrbit (arms t S)
  have hp := zero_lt_one.trans ht
  have hn := neg_ne_zero.mpr hp.ne'
  let g : ℂ → ℂ := fun x => (-t) • x
  have hc : (S.image (f ∘ g)).card = (S.image f).card :=
    card_image_eq_of_fibers fun _ _ _ _ => h.orbit_scale hp hn
  have hd : Disjoint (S.image f) (S.image (f ∘ g)) := by
    apply disjoint_left.mpr
    intro _ hx hy
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hy
    exact h.orbit_negative ht hx' hy he.symm
  have hz : f 0 ∉ S.image f ∪ S.image (f ∘ g) := by
    intro hh
    rcases mem_union.mp hh with hh|hh
    · obtain ⟨x,hx,he⟩ := mem_image.mp hh
      exact h.zero (((h.orbit_zero hp).mp he.symm) ▸ hx)
    obtain ⟨x,hx,he⟩ := mem_image.mp hh
    have he' : (-t) • x = 0 := (h.orbit_zero hp).mp he.symm
    exact h.zero (((smul_eq_zero.mp he').resolve_left hn) ▸ hx)
  change ((insert 0 (S ∪ S.image g)).image f).card = 2*(S.image f).card+1
  rw [image_insert,image_union,image_image,card_insert_of_notMem hz,
    card_union_of_disjoint hd,hc,two_mul]

theorem orbit_of_map (h₀ : F 0 = 0) (he : S.image F = S) (hx : F x = y) (t : ℝ) :
    pointOrbit (arms t S) x = pointOrbit (arms t S) y := by
  apply pointOrbit_eq.mpr
  refine ⟨F,?_,hx⟩
  have hh : F ∘ (fun x : ℂ => (-t) • x) = (fun x : ℂ => (-t) • x) ∘ F :=
    funext (fixed_smul h₀ _)
  rw [arms,image_insert,h₀,image_union,image_image,hh,←image_image,he]

theorem orbit_of_fix (hfix : ∀ F : PlaneMap, P.image F=P → F x=x) (hn : x ≠ y) :
    pointOrbit P x ≠ pointOrbit P y := by
  intro he
  obtain ⟨F,hF,hx⟩ := pointOrbit_eq.mp he
  exact hn ((hfix F hF).symm.trans hx)

end ShortAsym

end Directions.Critical
