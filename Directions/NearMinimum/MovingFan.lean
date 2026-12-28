module

public import Directions.NearMinimum.MovingTangent

/-!
# Exactly one old direction along a tangent

For a fixed vertex other than the point of contact the direction to
the moving point is injective as a function of the parameter. Thus
only a finite set of parameters needs to be excluded.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Cardinal

variable {a : ℕ} {s : Set ℝ} {P : Finset ℂ} {x p t : ℂ} {f : ℝ → ℂ}

theorem only_contact (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) (hp : ‖p‖ ≠ 1)
    (hn : x ≠ t) (he : fan p t = -(t*t)) : fan p x ≠ fan p t := by
  intro h
  have hh := fan_chord (p := p) (x := t) (y := x) (fun e => hp (e.symm ▸ ht))
    (fun e => hp (e.symm ▸ hx)) hn.symm h.symm
  rw [he,code_chord hx ht hn,neg_inj] at hh
  exact hn (mul_right_cancel₀ (unit_ne ht) hh.symm)

theorem fan_sweep (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) (hn : x ≠ t)
    (hi : Set.InjOn f s) (hp : ∀ r ∈ s, ‖f r‖ ≠ 1)
    (hv : ∀ r ∈ s, fan (f r) t = -(t*t)) :
    Set.InjOn (fun r => fan (f r) x) s := by
  intro r hr u hu he
  by_contra hne
  have hd : f r ≠ f u := fun e => hne (hi hr hu e)
  have h (y : ℂ) (hy : ‖y‖ = 1) (he : fan (f r) y = fan (f u) y) :
      fan (f r) y = code (f u-f r) := by
    have h1 : y ≠ f r := fun e => hp _ hr (e ▸ hy)
    have h2 : y ≠ f u := fun e => hp _ hu (e ▸ hy)
    have h3 (z : ℂ) : fan z y = fan y z := code_sub_swap ..
    rw [h3,h3 (f u)] at he
    rw [h3,fan_chord h1 h2 hd he]
  exact only_contact hx ht (hp _ hr) hn (hv _ hr)
    ((h _ hx he).trans (h _ ht ((hv _ hr).trans (hv _ hu).symm)).symm)

theorem avoid (hP : Phase.UnitSet P) (ht : t ∈ P)
    (hi : Set.InjOn f s) (hp : ∀ r ∈ s, ‖f r‖ ≠ 1)
    (hv : ∀ r ∈ s, fan (f r) t = -(t*t)) (hs : s.Infinite) :
    ∃ U ⊆ s, Cardinal.mk U = Cardinal.mk s ∧
      ∀ r ∈ U, ∀ x ∈ P, x ≠ t → fan (f r) x ∉ codes P := by
  let B (x : ℂ) := {r ∈ s | fan (f r) x ∈ codes P}
  have he (x : ℂ) (hx : x ∈ P.erase t) : (B x).Finite := by
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    have hinj := fan_sweep (hP _ hx) (hP _ ht) hn hi hp hv
    exact (finite_toSet (codes P)).of_injOn (fun _ hr => hr.2) (hinj.mono (fun _ hr => hr.1))
  let T := ⋃ x ∈ (↑(P.erase t) : Set ℂ), B x
  have hf : T.Finite := (finite_toSet (P.erase t)).biUnion he
  refine ⟨s \ T,Set.sdiff_subset,mk_sdiff_eq_left_of_finite hs hf,?_⟩
  intro r hr x hx hn hbad
  exact hr.2 (Set.mem_iUnion₂.mpr ⟨x,mem_erase.mpr ⟨hn,hx⟩,hr.1,hbad⟩)

theorem tangent_count (ha : 4 ≤ a) (ht : t ∈ roots a) (hp : ‖p‖ ≠ 1)
    (hf : fan p t = -(t*t)) (hu : ∀ x ∈ roots a, x ≠ t → fan p x ∉ codes (roots a)) :
    General (insert p (roots a)) ∧ (lines (insert p (roots a))).card = 2*a-1 := by
  have hz : 0 < a := by omega
  have hP : Phase.UnitSet (roots a) := fun _ hx => roots_unit hz hx
  have hn : p ∉ roots a := fun h => hp (hP _ h)
  have hi : Set.InjOn (fan p) (↑(roots a) : Set ℂ) := by
    intro x hx y hy he
    by_contra h
    have h1 : p ≠ x := fun e => hn (e.symm ▸ hx)
    have h2 : p ≠ y := fun e => hn (e.symm ▸ hy)
    have hm : fan p x ∈ codes (roots a) := by
      rw [fan_chord h1 h2 h he]
      exact code_sub_mem hy hx (Ne.symm h)
    by_cases h' : x = t
    · exact hu _ hy (fun e => h (h'.trans e.symm)) (he ▸ hm)
    exact hu _ hx h' hm
  have hr := OneLayer.of_dense hz (Subset.refl (roots a)) (by rw [card_roots hz]; omega)
  have hc : fan p t ∈ codes (roots a) := by
    rw [hr.dirs,hf]
    exact mem_image.mpr ⟨_,mul_mem_roots hz ht ht,neg_one_mul _⟩
  have he : codes (roots a) ∩ (roots a).image (fan p) = {fan p t} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc,mem_image_of_mem _ ht⟩))
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h2
    have hh : x = t := by_contra fun h => hu _ hx h h1
    rw [hh];exact mem_singleton_self _
  refine ⟨Filling.general_fan hP hi,?_⟩
  have hv := card_union_add_card_inter (codes (roots a)) ((roots a).image (fan p))
  rw [he,card_singleton,card_image_of_injOn hi,card_roots hz] at hv
  have hl : (codes (roots a)).card = a := by rw [hr.dirs,card_layer hz (neg_ne_zero.mpr one_ne_zero)]
  rw [card_lines,codes_insert hn]
  omega

end Moving

end Directions
