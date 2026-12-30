module

public import Lift30.Background.Orders.SightMean
public import Directions.NearMinimum.ApexRigid
public import Directions.Occupancy.Orthogonal

/-!
# A large Euclidean polygon subset determines the ambient metric
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def regular (P : Finset ℂ) (m : ℕ) :=
  ∃ u v : ℂ, u≠0 ∧ ∀ x∈P, v+u*x ∈ roots m

theorem plane (hu : u≠0) : ∃ G : PlaneMap, ∀ x, G x = v+u*x :=
  ⟨(multiplyBy u hu).trans (AffineEquiv.constVAdd ℝ ℂ v),fun _ => rfl⟩

theorem regular.fits (he : regular P (lines P).card) : Jet.fits P := by
  obtain ⟨u,v,hu,hv⟩ := he
  obtain ⟨G,hG⟩ := plane (v:=v) hu
  exact ⟨G,image_subset_iff.mpr (fun x hx => by rw [hG]; exact hv x hx)⟩

theorem match_circle (G : PlaneMap) (hh : 0<h) (ha : 5≤A.card)
    (hu : A ⊆ roots h) (hm : 0<m) (hv : A.image G ⊆ roots m) :
    ∃ w : ℂ, w≠0 ∧ ∀ x, G x ∈ roots m → w*x ∈ roots m := by
  have h₁ : Phase.UnitSet A := fun x hx => roots_unit hh (hu hx)
  have h₂ : ∀ x∈A, ‖G x‖=1 := fun _ hx => roots_unit hm (hv (mem_image_of_mem _ hx))
  have h₀ := fixed_centre G ha h₁ h₂
  have hg : G 1 ≠ 0 := h₀ ▸ G.injective.ne one_ne_zero
  rcases Symmetry.orthogonal G h₀ ha h₁ h₂ with he|he
  · refine ⟨G 1,hg,fun x hx => ?_⟩
    rwa [he,Symmetry.rotation_apply hg] at hx
  refine ⟨conj (G 1),by simpa only [map_ne_zero],fun x hx => ?_⟩
  rw [mem_roots hm] at hx ⊢
  have h := congrArg (starRingEnd ℂ) hx
  rwa [he,Symmetry.reflection_apply hg,map_pow,map_mul,starRingEnd_self_apply,map_one (starRingEnd ℂ)] at h

theorem promote (hh : 0<h) (hn : 5 ≤ A.card) (hs : A⊆P)
    (hu : u≠0) (hv : ∀ x∈A,v+u*x ∈ roots h)
    (hm : 0<m) (hg : P.image F ⊆ roots m) : regular P m := by
  obtain ⟨L,hL⟩ := plane (v:=v) hu
  have hc : A.image L ⊆ roots h := image_subset_iff.mpr fun x hx => by rw [hL];exact hv x hx
  have he : (A.image L).image (L.symm.trans F) ⊆ roots m := by
    simp only [image_image,Function.comp_def,AffineEquiv.trans_apply,AffineEquiv.symm_apply_apply]
    exact (image_mono F hs).trans hg
  obtain ⟨w,hw,hw'⟩ := match_circle _ hh (by rw [card_image_of_injective _ L.injective];exact hn)
    hc hm he
  refine ⟨w*u,w*v,mul_ne_zero hw hu,fun x hx => ?_⟩
  rw [mul_assoc,←mul_add,←hL]
  exact hw' _ (by rw [AffineEquiv.trans_apply,AffineEquiv.symm_apply_apply]
                  exact hg (mem_image_of_mem _ hx))

end Sight

end Directions
