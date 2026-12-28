module

public import Directions.NearMinimum.PoleIso

/-!
# Even size and an odd number of interior points

The two normal forms are distinguished by the existence of an
antipodal pair on the unique conic.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P : Finset ℂ} {n k : ℕ}

theorem Solo.plain_ne_far (hn : 4*k+5 < n) (he : Even n) (ho : Odd k) :
    affineClass (plain n k) ≠ affineClass (far n k) := by
  have hk := Nat.odd_iff.mp ho
  have v := plain_valid hn (Or.inl he)
  intro e
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp e.symm
  let x := -(Twin.bisector n (k+1))
  have ha : (roots n).erase x ⊆ far n k := subset_insert ..
  have hc : 7 ≤ ((roots n).erase x).card := by
    rw [card_erase_of_mem (far_gap hn he ho).mem,card_roots (by omega)]
    omega
  have hu : ∀ t ∈ (roots n).erase x, ‖t‖ = 1 :=
    fun t ht => roots_unit (by omega) (mem_erase.mp ht).2
  have a := pole_iso ha hc hu (solo_shape v.pos _) hF
  have hm (t) (ht : t ∈ (roots n).erase x) : F t ∈ roots (n-1) := by
    have hb := mem_image_of_mem F (ha ht)
    rw [hF,plain,config,mem_insert] at hb
    exact hb.resolve_left fun h => v.off (by rw [←h,a.norm,hu _ ht])
  obtain ⟨t,ht,ht'⟩ := roots_pair (by omega) he x
  have hn' : Odd (n-1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
  have hs := hm _ ht'
  rw [a.neg] at hs
  exact Pentagon.roots_free hn' _ (hm _ ht) hs

theorem even_odd_models (hn : 10^15 ≤ P.card) (hg : General P) (he : Even P.card)
    (hm : (lines P).card+4 ≤ 2*P.card) (hi : 2 ≤ (innerPoints P).card)
    (ho : Odd (innerPoints P).card) (hk : 4*(innerPoints P).card+37 < P.card) :
    affineClass P = affineClass (Solo.plain P.card (innerPoints P).card) ∨
    affineClass P = affineClass (Solo.far P.card (innerPoints P).card) := by
  obtain ⟨V,hs,hv,ha⟩ := half_convex hg (by omega) (by omega)
  obtain ⟨F,hF⟩ := alternatives (by decide) (seven_two.trans hn) hg (by omega) hs hv ha
  have h₁ := card_image_of_injective P F.injective
  have h₂ := card_inner_image F P
  have h₃ := card_lines_affine F P
  have hG := hg.image_affine F
  have hn' : 10^6 ≤ (P.image F).card := by omega
  have ho' : Odd (innerPoints (P.image F)).card := by rwa [h₂]
  obtain ⟨p,h,hp⟩ := hF.odd_inner_off hG hn' ho' (by omega) (by omega)
  obtain ⟨e,hS⟩ := hp.odd_inner_one hG hn' (by rwa [h₁]) ho' (by omega) (by omega)
  have h := Solo.two_models hS (by rwa [←e]) (by rw [←e,h₁]) (by rw [←e,h₂]) ho hk
  rwa [←e,affineClass_image] at h

theorem even_odd_classes (hn : 10^15 ≤ n) (he : Even n) (hi : 2 ≤ k)
    (ho : Odd k) (hk : 4*k+37 < n) :
    multiClasses n k (2*n-4) = {affineClass (Solo.plain n k),affineClass (Solo.far n k)} := by
  ext A
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨P,hg,hc,hk',hm,rfl⟩
    subst n k
    exact even_odd_models hn hg he (by omega) hi ho hk
  rintro (rfl|rfl)
  · exact Solo.plain_class (by omega) (Or.inl he)
  exact Solo.far_class (by omega) he ho

theorem even_odd_count (hn : 10^15 ≤ n) (he : Even n) (hi : 2 ≤ k)
    (ho : Odd k) (hk : 4*k+37 < n) :
    (multiClasses n k (2*n-4)).ncard = 2 := by
  rw [even_odd_classes hn he hi ho hk,Set.ncard_pair (Solo.plain_ne_far (by omega) he ho)]

end Directions
