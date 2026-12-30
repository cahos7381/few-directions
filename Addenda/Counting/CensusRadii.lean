module

public import Addenda.Counting.CensusOrbit

/-!
# Admissible radii and the one excluded residue class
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

def steps (h : ℕ) := (range (h/4)).image fun i => 2*i+1

def radii (h : ℕ) := if h%24 = 12 then (steps h).erase (h/4) else steps h

def factor (h : ℕ) := h/4 - if h%24 = 12 then 1 else 0

theorem mem_steps (hv : Even h) : r ∈ steps h ↔ 0 < r ∧ 2*r < h ∧ Odd r := by
  rw [steps,mem_image,Nat.odd_iff]
  rw [Nat.even_iff] at hv
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [mem_range] at hi
    omega
  intro hr
  exact ⟨r/2,mem_range.mpr (by omega),by omega⟩

theorem mem_radii (hv : Even h) : r ∈ radii h ↔ Twin.Admissible h r := by
  have h₁ := Nat.even_iff.mp hv
  rw [radii]
  split
  next hs =>
    rw [mem_erase,mem_steps hv]
    exact ⟨fun ⟨hn,hp,hl,ho⟩ => ⟨⟨hp,hl⟩,hv,ho,by omega⟩,
      fun a => ⟨by have := a.avoid;omega,a.start,a.stop,a.odd⟩⟩
  next hs =>
    rw [mem_steps hv]
    exact ⟨fun ⟨hp,hl,ho⟩ => ⟨⟨hp,hl⟩,hv,ho,by rw [Nat.odd_iff] at ho;omega⟩,
      fun a => ⟨a.start,a.stop,a.odd⟩⟩

theorem card_radii (hv : Even h) : (radii h).card = factor h := by
  have hc : (steps h).card = h/4 := by
    rw [steps,card_image_of_injective _ (by intro i j hij;dsimp at hij;omega),card_range]
  unfold radii factor
  split
  next hs =>
    rw [card_erase_of_mem ((mem_steps hv).mpr (by rw [Nat.odd_iff];omega)),hc]
  rw [hc,Nat.sub_zero]


def listClasses (h m : ℕ) := (radii h).biUnion (fun r => classesAt h r m)

theorem card_list (hv : Even h) (hh : 8 ≤ h) (m : ℕ) :
    2*(listClasses h m).card = factor h * (mass h m + bump h m) := by
  have hd : Set.PairwiseDisjoint (↑(radii h)) (fun r => classesAt h r m) := by
    intro r hr s hs hne
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hd
    obtain ⟨y,hy,hy'⟩ := mem_image.mp he
    exact hne (distinct ((mem_radii hv).mp hr) ((mem_radii hv).mp hs)
      (mem_filter.mp hx).1 (mem_filter.mp hy).1 (hx'.trans hy'.symm))
  rw [listClasses,card_biUnion hd,mul_sum,
    sum_congr rfl (fun _ hr => at_radius ((mem_radii hv).mp hr) hh m),sum_const,
    card_radii hv,smul_eq_mul]

end Census
end Deletion
end Triple

end Trace

end Directions
