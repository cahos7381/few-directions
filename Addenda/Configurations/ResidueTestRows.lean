module

public import Addenda.Configurations.ResidueTestGaps

/-!
# Equivalence of the integer test and the geometric two-direction certificate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Residue

open Wiring Turn Phase Shapes Turn.Copy
variable {A B C : Finset ℕ} {P S T : Finset ℂ} {x y z : ℂ}
    {u n m i j k l N J s t b : ℕ} {F : PlaneMap}


open scoped Classical

theorem row_iff (hN : 0<N) (ha : A⊆range N) :
    row N A k ↔ Certificate (A.image (vertex N)) k := by
  rw [Certificate,products_eq hN ha,card_image_of_injOn (inject ha)]
  constructor
  · rintro ⟨s,hs,t,ht,hn,hk⟩
    have hv := (near_iff (labels_range hN A) hs ht).mpr hn
    refine ⟨_,mem_image_of_mem _ hs,_,mem_image_of_mem _ ht,hv.1,hv.2,?_⟩
    rwa [tally_count ha (label_lt hN hs),tally_count ha (label_lt hN ht)]
  rintro ⟨x,hx,y,hy,hn,hf,hk⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  rw [tally_count ha (label_lt hN hs),tally_count ha (label_lt hN ht)] at hk
  exact ⟨s,hs,t,ht,(near_iff (labels_range hN A) hs ht).mp ⟨hn,hf⟩,hk⟩

theorem root_iff_zero (hN : 0<N) (ha : A⊆range N) :
    1∈A.image (vertex N) ↔ 0∈A := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact ((vertex_inj (mem_range.mp (ha hi)) hN).mp (he.trans (vertex_zero N).symm)) ▸ hi
  intro h
  exact mem_image.mpr ⟨0,h,vertex_zero N⟩

theorem covers (hN : 0<N) (hJ : 0<J) :
    A.image (vertex N) ⊆ roots J ↔ ∀ x∈A,(J*x)%N=0 := by
  rw [image_subset_iff]
  exact forall_congr' (fun x => forall_congr' (fun _ =>
    (mem_roots hJ).trans (vertex_pow hN x J)))

theorem fits_at (hN : 0<N) (hJ : 0<J) (ha : A⊆range N) (hc : 5≤A.card) (h₀ : 0∈A) :
    FitsOrder (A.image (vertex N)) J ↔ ∀ x∈A,(J*x)%N=0 := by
  rw [←covers hN hJ]
  let I : PlaneMap := AffineEquiv.refl ℝ ℂ
  have hi : (A.image (vertex N)).image I=A.image (vertex N) := image_id
  constructor
  · intro hf
    have h := hf.normal (L:=I) hJ (by rwa [card_image_of_injOn (inject ha)])
      (by rw [hi];exact unit_image N A) (by rw [hi];exact (root_iff_zero hN ha).mpr h₀)
    rwa [hi] at h
  exact fun h => ⟨I,by rwa [hi]⟩

theorem primitive_iff (hN : 0<N) (ha : A⊆range N) (hc : 5≤A.card) (h₀ : 0∈A) :
    primitive N A ↔ ExactOrder (A.image (vertex N)) N := by
  rw [exact_iff (by rwa [card_image_of_injOn (inject ha)])]
  have hf := (fits_at hN hN ha hc h₀).mpr ((covers hN hN).mp (contained hN A))
  constructor
  · intro h
    refine ⟨hN,hf,?_⟩
    intro J hJ hj
    by_contra! hlt
    obtain ⟨x,hx,he⟩ := h J (mem_range.mpr hlt) hJ
    exact he ((fits_at hN hJ ha hc h₀).mp hj x hx)
  rintro ⟨_,_,h⟩ J hm hJ
  by_contra! he
  exact (mem_range.mp hm).not_ge (h J hJ ((fits_at hN hJ ha hc h₀).mpr he))

end Turn.Residue

end Directions
