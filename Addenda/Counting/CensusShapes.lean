module

public import Addenda.Counting.CensusRadii

/-!
# Every class with a prescribed count has a representative on the finite list
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

namespace Census
variable {r s l' : ℕ} {P Q : Finset ℂ} {D : Set (Finset ℂ)}

def shapes (n m : ℕ) : Set (Set (Finset ℂ)) := {D | ∃ P A : Finset ℂ,
  P.card = n ∧ General P ∧ (lines P).card+4 ≤ 2*n ∧ A ⊆ P ∧ OnConic A ∧ P.card = A.card+2 ∧
    twoAway P ∧ count P 6 = m ∧ affineClass P = D}

theorem to_list (hv : Twin.Valid h u) (hh : 8 ≤ h) (hx : x ∈ roots h)
    (hm : count (puncture h u x) 6 = m) : affineClass (puncture h u x) ∈ listClasses h m := by
  obtain ⟨r,a,y,hy,he,_⟩ := hv.erase_normal (by omega) hx
  rw [puncture_eq hv hx]
  exact mem_biUnion.mpr ⟨r,(mem_radii hv.even).mpr a,mem_image.mpr
    ⟨y,mem_filter.mpr ⟨hy,(same hv a.valid hx hy he).symm.trans hm⟩,he.symm⟩⟩

theorem of_list (hv : Even h) (hh : 8 ≤ h) (hd : D ∈ listClasses h m) : D ∈ shapes (h+1) m := by
  obtain ⟨r,hr,hD⟩ := mem_biUnion.mp hd
  have a := (mem_radii hv).mp hr
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hD
  obtain ⟨ht,hm⟩ := mem_filter.mp ht
  obtain ⟨hc,hg,hl,ha,hq,_⟩ := model a.valid hh ht
  refine ⟨_,_,hc,hg,hl.le,Trim.sub ..,hq,?_,ha,hm,?_⟩
  · rw [hc,card_erase_of_mem ht,card_roots a.pos]
    omega
  rw [puncture_eq a.valid ht]
  rfl

theorem exact_list (hn : 55002 ≤ n) (ho : Odd n) (m : ℕ) :
    shapes n m = ↑(listClasses (n-1) m) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  ext D
  constructor
  · rintro ⟨P,A,rfl,hg,hm,hs,hq,hc,he,rfl,rfl⟩
    obtain ⟨F,u,t,hu,ht,hF⟩ := Deletion.normal he hg hs hq hc.le hn ho hm
    rw [affineClass_eq_iff.mpr ⟨F,hF⟩]
    exact to_list hu (by omega) ht (by rw [←hF,count_affine])
  intro hd
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
    of_list hv (by omega) (show D ∈ listClasses (n-1) m from hd)

end Census
end Deletion
end Triple

end Trace

end Directions
