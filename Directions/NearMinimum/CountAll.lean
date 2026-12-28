module

public import Directions.NearMinimum.LowCounts
public import Directions.NearMinimum.OddFourCount
public import Directions.NearMinimum.EvenFourCount
public import Directions.Occupancy.Statement

/-!
# Counting the affine equivalence classes for all m ≤ 2n−4

The geometric conditions in the final statement use the subspaces of
the real plane, the usual interior of the convex hull, and images under
invertible real affine maps. The answer is a computable integer.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Phase

variable {n m : ℕ}

/-- The count for m ≤ 2n−4. No assertion is made for larger m. -/
def classCount (n m : ℕ) : ℕ :=
  if m+4 = 2*n then
    if Even n then 1 + EvenRim.divisorSum (n-1)
    else if 5 ∣ n then 2^((n/5-3)/2) else 0
  else lowCount n m

theorem count_through_four (hn : 60000 ≤ n) (hm : m+4 ≤ 2*n) :
    (shapes n m).Finite ∧ (shapes n m).ncard = classCount n m := by
  unfold classCount
  split
  next he =>
    rw [show m = 2*n-4 by omega]
    by_cases h : Even n
    · rw [ite_eq_left h]
      exact even_four_count hn h
    rw [ite_eq_right h]
    exact odd_four_count hn (Nat.not_even_iff_odd.mp h)
  next he => exact low_count hn (by omega)

theorem literal_shapes (n m : ℕ) :
    {C : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card = n ∧
       (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
         ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
       (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
       {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
         L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
       C = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = shapes n m := by
  ext C
  simp only [shapes,Set.mem_ofPred_eq,lines_as_set,Set.ncard_coe_finset]
  constructor
  · rintro ⟨P,hc,hg,⟨p,⟨hp,hi⟩,hu⟩,hl,rfl⟩
    exact ⟨P,p,hc,hg,(single_iff_unique hg).mpr ⟨hp,hi,fun x hx he => hu x ⟨hx,he⟩⟩,hl,rfl⟩
  rintro ⟨P,p,hc,hg,hi,hl,rfl⟩
  obtain ⟨hp,he,hu⟩ := (single_iff_unique hg).mp hi
  exact ⟨P,hc,hg,⟨p,⟨hp,he⟩,fun x hx => hu x hx.1 hx.2⟩,hl,rfl⟩

theorem direction_class_count (hn : 60000 ≤ n) (hm : m+4 ≤ 2*n) :
    let C := {A : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card = n ∧
       (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
         ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
       (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
       {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
         L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
       A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}}
    C.Finite ∧ C.ncard = classCount n m := by
  have he := count_through_four hn hm
  rw [← literal_shapes] at he
  exact he

/-- With the centred ellipse assumption the low count needs at most 147 points. -/
def onEllipse (n m : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ (P : Finset ℂ) (z : ℂ), P.card = n ∧ General P ∧ SingleInterior P z ∧
    CentredEllipse P z ∧ (lines P).card = m ∧ affineClass P = C}

theorem order_centred {q h t : ℕ} (ho : Odd h) (hc : t+n = q*h+1) (ht : 2*t+3 ≤ h) :
    (↑(atOrder (q*h) h t) : Set (Set (Finset ℂ))) ⊆ onEllipse n ((2*q-1)*h) := by
  intro C hC
  obtain ⟨S,D,hS,hd,hc',rfl⟩ := mem_atOrder.mp hC
  obtain ⟨T,hf⟩ := hS.fits hd (by omega)
  rw [Nat.mul_div_cancel _ ho.pos] at hf
  refine ⟨_,0,?_,hf.general,hf.interior,?_,hf.count,rfl⟩
  · have he := card_sdiff_add_card_eq_card hd
    rw [hS.size] at he
    rw [card_insert_of_notMem hf.zero]
    omega
  exact ⟨AffineEquiv.refl _ _,rfl,fun _ hx hn => hf.units _ ((mem_insert.mp hx).resolve_left hn)⟩

theorem count_centred_low (hn : 147 ≤ n ∨ m+6 ≤ 2*n) (hm : m+5 ≤ 2*n) :
    (onEllipse n m).Finite ∧ (onEllipse n m).ncard = lowCount n m := by
  classical
  have he : onEllipse n m = (↑(allClasses n m) : Set (Set (Finset ℂ))) := by
    ext C
    constructor
    · rintro ⟨P,p,rfl,hg,hi,hc,rfl,rfl⟩
      obtain ⟨q,h,hs,hs'⟩ : ∃ q h, InPattern P p q h ∧ (lines P).card = (2*q-1)*h := by
        rcases hn with hn|hn
        · exact centred_cyclic_five hg hi.1 hc hn hm
        have ho := centred_six_odd hg hi.1 hc hn
        rw [Nat.odd_iff] at ho
        exact centred_cyclic hg hi.1 hc (by omega)
      exact mem_allClasses hs hs'
    intro hC
    obtain ⟨h,hh,hs⟩ := mem_biUnion.mp hC
    obtain ⟨_,ho,_,_,he,_⟩ := mem_filter.mp hh
    obtain ⟨hc,ht⟩ := eligible_bound hm hh
    rw [he]
    exact order_centred ho hc ht hs
  rw [he,Set.ncard_coe_finset]
  exact ⟨finite_toSet _,allClasses_card hm⟩

end Directions
