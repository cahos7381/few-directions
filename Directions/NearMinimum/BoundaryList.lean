module

public import Directions.NearMinimum.TwinIndex

/-!
# Finite boundary cases for arbitrary positive hull density

Odd cardinality or an odd number of interior points suffices
for a finite list. The bound on k only enters through the
conic reduction.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {C n k : ℕ} {P Q : Finset ℂ} {p : ℂ} {h : ℕ}

open scoped Classical in
def boundaryList (n k : ℕ) := Solo.classList n k ∪ Twin.available n k

def boundaryCount (n k : ℕ) := (Solo.indices n k).card + Twin.twinCount n k

theorem boundaryList_card (hn : 9 ≤ n) (k : ℕ) :
    (boundaryList n k).card = boundaryCount n k := by
  classical
  rw [boundaryList,card_union_of_disjoint (Twin.disjoint_models hn),
    Solo.classList_card,Twin.available_card hn,boundaryCount]

theorem boundaryList_sub (hn : 9 ≤ n) :
    (↑(boundaryList n k) : Set (Set (Finset ℂ))) ⊆ multiClasses n k (2*n-4) := by
  classical
  rw [boundaryList,coe_union,←Solo.models_eq]
  exact Set.union_subset (Solo.models_sub ..) (Twin.available_sub hn)

theorem OddBoundary.mem (a : OddBoundary Q p h) (hl : 40 < h)
    (hg : General Q) (hn : 9 ≤ n) (hc : Q.card = n) (hk : (innerPoints Q).card = k) :
    affineClass Q ∈ boundaryList n k := by
  classical
  rw [boundaryList,mem_union]
  rcases a with ⟨A,e,hS⟩|⟨v,x,hx,e⟩
  · left
    rw [←mem_coe,←Solo.models_eq]
    subst Q
    obtain ⟨r,D,f,F,hF⟩ := Solo.normalized hS hg hl
    exact ⟨_,_,_,f,by rw [←hF,card_image_of_injective _ F.injective,hc],
      by rw [←hF,card_inner_image,hk],by rw [←hF,affineClass_image]⟩
  right
  subst Q
  exact v.in_available (by omega) hx hc hk

theorem boundary_classes (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (ho : Odd n ∨ Odd k) :
    multiClasses n k (2*n-4) = ↑(boundaryList n k) := by
  have hl := (sevenThreshold_large hc).trans hn
  refine Set.Subset.antisymm ?_ (boundaryList_sub (by omega))
  rintro _ ⟨P,hg,hc',hk,hm,rfl⟩
  have ho' : Odd P.card ∨ Odd (innerPoints P).card := by rwa [hc',hk]
  obtain ⟨F,h,p,hh,he⟩ := odd_reduction hc (by omega) hg ho' (by omega) (by omega)
    (by rwa [hc',hk])
  rw [←affineClass_image F]
  exact he.mem hh (hg.image_affine F) (by omega)
    ((card_image_of_injective P F.injective).trans hc') ((card_inner_image F P).trans hk)

theorem boundary_count (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (ho : Odd n ∨ Odd k) :
    (multiClasses n k (2*n-4)).Finite ∧
    (multiClasses n k (2*n-4)).ncard = boundaryCount n k := by
  have hl := (sevenThreshold_large hc).trans hn
  rw [boundary_classes hc hn hi ha ho,Set.ncard_coe_finset,boundaryList_card (by omega)]
  exact ⟨finite_toSet _,rfl⟩

theorem boundary_iff (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (ho : Odd n ∨ Odd k) :
    Attains n k (2*n-4) ↔ 0 < boundaryCount n k := by
  obtain ⟨hf,ht⟩ := boundary_count hc hn hi ha ho
  rw [←ht,Set.ncard_pos hf]
  constructor
  · rintro ⟨P,hc,hg,hk,hm⟩
    exact ⟨_,P,hg,hc,hk,hm,rfl⟩
  rintro ⟨_,P,hg,hc,hk,hm,_⟩
  exact ⟨P,hc,hg,hk,hm⟩

end Directions
