module

public import Addenda.Counting.CensusTable

/-!
# The total number of classes, before specifying the six-point count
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

def population (n : ℕ) := ⋃ m, shapes n m

def fullList (h : ℕ) := (radii h).biUnion fun r =>
  (roots h).image (Twin.deletion h (Twin.pole h r))

theorem all_shapes (hn : 55002 ≤ n) (ho : Odd n) : population n = ↑(fullList (n-1)) := by
  ext D
  rw [population,Set.mem_iUnion]
  constructor
  · rintro ⟨m,hm⟩
    rw [exact_list hn ho] at hm
    obtain ⟨r,hr,hD⟩ := mem_biUnion.mp hm
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hD
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨x,(mem_filter.mp hx).1,hx'⟩⟩
  intro hd
  obtain ⟨r,hr,hD⟩ := mem_biUnion.mp hd
  obtain ⟨x,hx,hx'⟩ := mem_image.mp hD
  refine ⟨count (puncture (n-1) (Twin.pole (n-1) r) x) 6,?_⟩
  rw [exact_list hn ho]
  exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,hx'⟩⟩

theorem full_at (a : Twin.Admissible h r) (hh : 8 ≤ h) :
    ((roots h).image (Twin.deletion h (Twin.pole h r))).card = (h+2)/4 := by
  have he := a.orbit_count (D := roots h) hh (Subset.refl _) (fun _ hx => a.valid.orbit_sub hx)
  rw [card_roots a.pos,a.perp_count] at he
  split at he <;> omega

theorem count_full (hv : Even h) (hh : 8 ≤ h) : (fullList h).card = factor h * ((h+2)/4) := by
  have hd : Set.PairwiseDisjoint (↑(radii h)) (fun r =>
      (roots h).image (Twin.deletion h (Twin.pole h r))) := by
    intro r hr s hs hne
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hd
    obtain ⟨y,hy,hy'⟩ := mem_image.mp he
    exact hne (distinct ((mem_radii hv).mp hr) ((mem_radii hv).mp hs) hx hy (hx'.trans hy'.symm))
  rw [fullList,card_biUnion hd,
    sum_congr rfl (fun _ hr => full_at ((mem_radii hv).mp hr) hh),sum_const,card_radii hv,smul_eq_mul]

theorem incompatible (hne : m ≠ k) : Disjoint (shapes n m) (shapes n k) := by
  refine Set.disjoint_left.mpr ?_
  rintro D ⟨P,A,_,_,_,_,_,_,_,hp,rfl⟩ ⟨Q,B,_,_,_,_,_,_,_,hq,he⟩
  obtain ⟨F,rfl⟩ := affineClass_eq_iff.mp he
  rw [count_affine] at hp
  exact hne (hp.symm.trans hq)

end Census
end Deletion
end Triple

end Trace

end Directions
