module

public import Addenda.Angles.Grid28Circle

/-!
# Adding the centre neither merges classes nor creates a circular sample
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

theorem sample_centre (hu : UnitSet P) (hv : UnitSet Q) (hp : 6≤P.card) (F : PlaneMap)
    (he : (insert 0 P).image F=insert 0 Q) : F 0=0 := by
  let S := P.erase (F.symm 0)
  have hs : 5≤S.card := by
    by_cases hx : F.symm 0∈P
    · have := card_erase_add_one hx
      unfold S;omega
    rw [show S=P.erase (F.symm 0) from rfl,erase_eq_of_notMem hx]
    omega
  refine fixed_centre F hs (fun _ hx => hu _ (mem_erase.mp hx).2) ?_
  intro x hx
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  have hh := he.subset (mem_image_of_mem F (show x∈insert 0 P from mem_insert_of_mem hx))
  rcases mem_insert.mp hh with h|h
  · exact (hx' (F.injective (by rw [h,F.apply_symm_apply]))).elim
  exact hv _ h

theorem centre_iff (hu : UnitSet P) (hv : UnitSet Q) (hp : 6≤P.card) :
    affineClass (insert 0 P)=affineClass (insert 0 Q) ↔ affineClass P=affineClass Q := by
  rw [affineClass_eq_iff,affineClass_eq_iff]
  constructor
  · rintro ⟨F,he⟩
    have hf := sample_centre hu hv hp F he
    have hq : 0∉Q := fun h => unit_ne (hv _ h) rfl
    have hp' : 0∉P := fun h => unit_ne (hu _ h) rfl
    have h := image_erase F.injective (insert 0 P) 0
    rw [he,hf,erase_insert hp',erase_insert hq] at h
    exact ⟨_,h⟩
  rintro ⟨F,he⟩
  have hf := fixed_centre F (by omega : 5≤P.card) hu
    (fun _ hx => hv _ (he.subset (mem_image_of_mem _ hx)))
  exact ⟨F,by rw [image_insert,hf,he]⟩

theorem centre_not_round (hu : UnitSet P) (hv : UnitSet Q) (hp : 5≤P.card) :
    affineClass (insert 0 P)≠affineClass Q := by
  intro he
  obtain ⟨F,hf⟩ := affineClass_eq_iff.mp he
  have h (x : ℂ) (hx : x∈insert 0 P) := hv _ (hf.subset (mem_image_of_mem F hx))
  have hm := fixed_centre F hp hu (fun _ hx => h _ (mem_insert_of_mem hx))
  exact unit_ne (h _ (mem_insert_self ..)) hm

theorem separated (ht : UnitSet T) (ho : Odd T.card) (hh : 0<h) (hn : 6≤n) :
    Disjoint (circular T h n) (centred T h n) := by
  apply disjoint_left.mpr
  intro Z hz hz'
  obtain ⟨Q,hq,rfl⟩ := mem_image.mp hz
  obtain ⟨X,hx,hq⟩ := mem_biUnion.mp hq
  obtain ⟨Y,hy,hz'⟩ := mem_biUnion.mp hz'
  obtain ⟨P,hp,he⟩ := mem_image.mp hz'
  have hu := (in_catalogue ht ho).mp (mem_filter.mp hy).1
  have hv := (in_catalogue ht ho).mp hx
  obtain ⟨hP,hp⟩ := mem_powersetCard.mp hp
  have hQ := (mem_powersetCard.mp hq).1
  exact centre_not_round (P:=P) (Q:=Q) (fun _ hx => hu.unit.lifted hh _ (hP hx))
    (fun _ hx => hv.unit.lifted hh _ (hQ hx)) (by omega) he

end LatticeGrid

end Bands
end Directions
