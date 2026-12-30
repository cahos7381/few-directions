/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpCross
public import Lift30.Incidence.CapSharpModels

/-!
# How many old directions can a single exceptional fan use?

The general-position estimate charges a tangent twice in the bound of Fu
and once in the count of lost directions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim Chord Polar
variable {P A C : Finset ℂ} {p : ℂ} {h D k : ℕ}

theorem ray_lower (hh : 0 < h) (hs : C ⊆ roots h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (ha : ∀ x ∈ C, code x ≠ code p) :
    C.card ≤ (outside h C p).card + (C ∩ hits h p).card := by
  let T := C \ hits h p
  have hu (x) (hx : x ∈ T) : x ∈ roots h := hs (mem_sdiff.mp hx).1
  have ht (x) (hx : x ∈ T) : fan p x ∉ layer h (-1) := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    intro hf
    apply hn
    refine mem_hits.mpr ⟨hs hx,partner_mem hh (hs hx) hf,?_⟩
    have he := roots_unit hh (hs hx)
    exact fun hd => ha x hx ((code_unit he).trans ((Fu.diameter_iff he hp ho).mp hd))
  have hi : Set.InjOn (fan p) ↑T := by
    intro x hx y hy e
    by_contra hne
    apply ht x hx
    have h₁ := roots_unit hh (hu x hx)
    have h₂ := roots_unit hh (hu y hy)
    rw [fan_chord (p := p) (x := x) (y := y) (fun he => ho (he.symm ▸ h₁))
      (fun he => ho (he.symm ▸ h₂)) hne e,code_chord h₂ h₁ (Ne.symm hne)]
    exact mem_image.mpr ⟨_,mul_mem_roots hh (hu y hy) (hu x hx),neg_one_mul _⟩
  have hm : T.image (fan p) ⊆ outside h C p := image_subset_iff.mpr fun x hx =>
    mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp hx).1,ht x hx⟩
  have hc := card_le_card hm
  rw [card_image_of_injOn hi] at hc
  rw [← card_sdiff_add_card_inter C (hits h p)]
  exact Nat.add_le_add_right hc _

theorem gp_charge (hg : General P) (hs : A ⊆ P) (hm : p ∈ P)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hh : 0 < h) (ha : A ⊆ roots h) :
    2*(both A ∩ hits h p).card ≤ (roots h \ A).card + imbalance A + 12 := by
  let T := A ∩ hits h p
  let V := T.filter fun x => ¬ partner p x = x
  have hi := (Fu.hit_sample hh hp ho).hj
  have hv : (V.image (partner p)) ⊆ roots h \ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hhit⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨(mem_hits.mp hhit).2.1,
      partner_missing hg hs hm (fun h => ho (roots_unit hh (ha h)))
        (fun _ h => roots_unit hh (ha h)) hx he⟩
  have hc := card_le_card hv
  have hs' : T ⊆ hits h p := inter_subset_right
  rw [card_image_of_injOn (hi.mono (coe_subset.mpr ((filter_subset ..).trans hs')))] at hc
  have hd := card_filter_add_card_filter_not (s:=T) (fun x => partner p x = x)
  have hw := Fu.weighted_bound hh hp ho
  have h₁ := card_le_card (filter_subset_filter (fun x => partner p x = x) hs')
  have h₂ := card_le_card (show both A ∩ hits h p ⊆ hits h p from inter_subset_right)
  have h₃ : both A ∩ hits h p ⊆ T ∪ (both A \ A) := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_inter.mp hx
    by_cases hu : x ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨hu,hh⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hu⟩)
  have h₄ := (card_le_card h₃).trans (card_union_le ..)
  rw [card_sdiff_of_subset (show A ⊆ both A from subset_union_left),← imbalance] at h₄
  unfold Fu.weight at hw
  omega

namespace Extreme

theorem ray_control (g : Extreme P A (k+1) h) (hb : LineBound (insert 0 P) 3)
    (hx : p ∈ (P \ A).erase 0) :
    (both A).card ≤ (outside h (both A) p).card + (both A ∩ hits h p).card := by
  have g' : Extreme (insert 0 P) A (k+1) h := by
    by_cases hz : 0 ∈ P
    · rwa [insert_eq_of_mem hz]
    exact g.adjoin hz
  obtain ⟨hp,hh⟩ := mem_erase.mp hx
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hh
  have hh' : p ∈ (insert 0 P \ A).erase 0 :=
    mem_erase.mpr ⟨hp,mem_sdiff.mpr ⟨mem_insert_of_mem hm,hn⟩⟩
  apply ray_lower g.pos (Trim.double g.pos g.even g.layer.sub) hp (g.off _ hh)
  intro x hx
  rcases mem_both.mp hx with hx|hx
  · exact g'.radial_free hb (mem_insert_self ..) hh' hx
  simpa using g'.radial_free hb (mem_insert_self ..) hh' hx

theorem cap_ray (g : Extreme P A (k+1) h) (hb : LineBound (insert 0 P) 3)
    (hx : p ∈ (P \ A).erase 0) : (both A).card ≤ (outside h (both A) p).card + 12 := by
  obtain ⟨hp,hh⟩ := mem_erase.mp hx
  exact (g.ray_control hb hx).trans (Nat.add_le_add_left
    ((card_le_card inter_subset_right).trans (Fu.twelve g.pos hp (g.off _ hh))) _)

theorem gp_ray (g : Extreme P A (k+1) h) (hg : General P)
    (hx : p ∈ (P \ A).erase 0) :
    2*(both A).card ≤ 2*(outside h (both A) p).card + (roots h \ A).card + imbalance A + 12 := by
  obtain ⟨hp,hh⟩ := mem_erase.mp hx
  have := g.ray_control ((LineBound.of_general hg).insert_point 0) hx
  have := gp_charge hg g.sub (mem_sdiff.mp hh).1 hp (g.off _ hh) g.pos g.layer.sub
  omega

end Extreme
end Directions.BandGap.Lift.CapSharp
