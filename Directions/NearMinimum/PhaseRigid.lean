module

public import Directions.NearMinimum.PhaseRecover

/-!
# An equivalence after deletion extends to the full rims

Products recover the order of the rotations, for both direct and
indirect isometries. Every rotation orbit still contains a vertex,
so the entire original rim can then be recovered.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Complex Symmetry
open scoped ComplexConjugate

variable {N M h k : ℕ} {S T D E : Finset ℂ} {c x : ℂ} {F : PlaneMap}

def trimmed (S D : Finset ℂ) := insert 0 (S \ D)

def Standard (F : PlaneMap) :=
  F 1 ≠ 0 ∧ (F = rotation (F 1) ∨ F = reflection (F 1))

theorem Template.maps (hS : Template S N h) (hT : Template T M k)
    (hd : D ⊆ S) (he : E ⊆ T) (ht : 2*D.card+3 ≤ h) (hv : 2*E.card+3 ≤ k)
    (hn : 5 ≤ (S \ D).card) (hf : (trimmed S D).image F = trimmed T E) :
    F 0 = 0 ∧ (S \ D).image F = T \ E ∧ Standard F := by
  obtain ⟨_,hs⟩ := hS.fits hd ht
  obtain ⟨_,hu⟩ := hT.fits he hv
  have hi : SingleInterior (trimmed S D) 0 := hs.interior
  have hi' : SingleInterior (trimmed T E) 0 := hu.interior
  have h0 : F 0 = 0 := by
    by_contra hh
    apply hi.not_vertex
    rw [← vertex_iff F,hf]
    exact hi'.vertex (by rw [← hf];exact mem_image_of_mem _ hi.1) hh
  have hb : (S \ D).image F = T \ E := by
    unfold trimmed at hf
    rw [image_insert,h0] at hf
    have hz : 0 ∉ (S \ D).image F := by
      intro hx
      obtain ⟨u,hu',hu''⟩ := mem_image.mp hx
      exact hs.zero ((F.injective (hu''.trans h0.symm)) ▸ hu')
    have hh := congrArg (fun A : Finset ℂ => A.erase 0) hf
    simpa only [erase_insert hz,erase_insert hu.zero] using hh
  refine ⟨h0,hb,show F 1 ≠ 0 by exact h0 ▸ F.injective.ne one_ne_zero,?_⟩
  exact orthogonal F h0 hn hs.units fun _ hx => hu.units _ (by rw [← hb];exact mem_image_of_mem _ hx)

theorem conj_root (hh : 0 < h) (hc : c ∈ roots h) : conj c ∈ roots h := by
  rw [mem_roots hh,← map_pow,(mem_roots hh).mp hc,map_one]

theorem Standard.products (hF : Standard F) (hh : 0 < h) (hc : c ∈ roots h) :
    ∃ d ∈ roots h, ∀ x y u v : ℂ, u*v = d*(x*y) → F u * F v = c*(F x * F y) := by
  obtain ⟨hz,hz'|hz'⟩ := hF
  · refine ⟨_,hc,?_⟩
    intro x y u v he
    rw [hz',rotation_apply hz,rotation_apply hz,rotation_apply hz,rotation_apply hz,
      mul_mul_mul_comm,he]
    ring
  refine ⟨_,conj_root hh hc,?_⟩
  intro x y u v he
  rw [hz',reflection_apply hz,reflection_apply hz,reflection_apply hz,reflection_apply hz,
    mul_mul_mul_comm,← map_mul (starRingEnd ℂ),he,map_mul (starRingEnd ℂ),
    conj_conj,map_mul (starRingEnd ℂ)]
  ring

theorem Standard.rotate (hF : Standard F) (hh : 0 < h) (hc : c ∈ roots h) (x : ℂ) :
    ∃ d ∈ roots h, F (c*x) = d * F x := by
  obtain ⟨hz,hz'|hz'⟩ := hF
  · exact ⟨_,hc,by rw [hz',rotation_apply hz,rotation_apply hz];ring⟩
  exact ⟨_,conj_root hh hc,by rw [hz',reflection_apply hz,reflection_apply hz,map_mul];ring⟩

theorem Template.root_sub (hS : Template S N h) (hT : Template T M k)
    (ht : 2*D.card < h) (hv : 2*E.card < k) (hF : Standard F)
    (he : (S \ D).image F = T \ E) : roots h ⊆ roots k := by
  intro c hc
  obtain ⟨d,hd,hd'⟩ := hF.products hS.properties.1.pos hc
  rw [← hT.recovered hv]
  intro z hz
  rw [← he] at hz ⊢
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hm := (hS.recovered ht).mpr hd _ (mul_mem_mul hx hy)
  obtain ⟨u,hu,v,hw,hv'⟩ := mem_mul.mp hm
  exact mem_mul.mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hw,hd' _ _ _ _ hv'⟩

theorem Template.image_sub (hS : Template S N h) (hT : Template T M k)
    (ht : 2*D.card < h) (hv : 2*E.card < k) (hF : Standard F)
    (he : (S \ D).image F = T \ E) : S.image F ⊆ T := by
  refine image_subset_iff.mpr ?_
  intro x hx
  obtain ⟨u,hu,hu'⟩ := hS.orbit (by omega : D.card < h) hx
  obtain ⟨v,hh,he'⟩ := hF.rotate hS.properties.1.pos hu x
  have hm := mem_image_of_mem F hu'
  rw [he,he'] at hm
  have ht' := hS.root_sub hT ht hv hF he hh
  have hi := hT.stable (inv_mem_roots hT.properties.1.pos ht') (mem_sdiff.mp hm).1
  rwa [inv_mul_cancel_left₀ (unit_ne (roots_unit hT.properties.1.pos ht'))] at hi

theorem Template.enough (hS : Template S N h) (hd : D ⊆ S) (ht : 2*D.card+3 ≤ h) :
    5 ≤ (S \ D).card := by
  have hle := Nat.le_of_dvd (by have := hS.pos;omega : 0 < N) hS.properties.2
  have hlt : h < N := lt_of_le_of_ne hle fun he => Nat.not_even_iff_odd.mpr hS.properties.1
    (he.symm ▸ hS.even)
  have h2 : 2*h ≤ N := by
    obtain ⟨j,hj⟩ := hS.properties.2
    have h0 : 2 ≤ j := by
      by_contra! hh
      rcases (by omega : j = 0 ∨ j = 1) with rfl|rfl <;> simp_all
    exact (Nat.mul_le_mul_right h h0).trans_eq ((mul_comm j h).trans hj.symm)
  have hcard := card_sdiff_add_card_eq_card hd
  rw [hS.size] at hcard
  omega

theorem Template.rigid (hS : Template S N h) (hT : Template T M k)
    (hd : D ⊆ S) (he : E ⊆ T) (ht : 2*D.card+3 ≤ h) (hv : 2*E.card+3 ≤ k)
    (hf : (trimmed S D).image F = trimmed T E) :
    h = k ∧ N = M ∧ F 0 = 0 ∧ S.image F = T ∧ D.image F = E := by
  obtain ⟨h0,h1,h2⟩ := hS.maps hT hd he ht hv (hS.enough hd ht) hf
  have hf' : (trimmed T E).image F.symm = trimmed S D := by rw [← hf,image_affine_symm]
  obtain ⟨_,h3,h4⟩ := hT.maps hS he hd hv ht (hT.enough he hv) hf'
  have hr : roots h = roots k := Subset.antisymm
    (hS.root_sub hT (by omega) (by omega) h2 h1) (hT.root_sub hS (by omega) (by omega) h4 h3)
  have hh : h = k := by
    rw [← card_roots hS.properties.1.pos,hr,card_roots hT.properties.1.pos]
  have hs := hS.image_sub hT (by omega) (by omega) h2 h1
  have hu := card_le_card (hT.image_sub hS (by omega) (by omega) h4 h3)
  rw [card_image_of_injective _ F.symm.injective] at hu
  have hfS := eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ F.injective];exact hu)
  have hc := congrArg Finset.card hfS
  rw [card_image_of_injective _ F.injective,hS.size,hT.size] at hc
  refine ⟨hh,hc,h0,hfS,?_⟩
  rw [← Finset.sdiff_sdiff_eq_self hd,image_sdiff _ _ F.injective,hfS,h1,Finset.sdiff_sdiff_eq_self he]

end Phase

end Directions
