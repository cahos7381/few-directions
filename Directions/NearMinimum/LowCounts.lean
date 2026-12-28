module

public import Directions.NearMinimum.PhaseClasses
public import Directions.Occupancy.GapFive

/-!
# Exact affine class counts through 2n−5

An integer-only formula. Each eligible order of a polygon contributes
a Möbius sum for its phases, multiplied by a Burnside sum for the
deletions. Even when several orders can occur, the contributions do
not overlap.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Phase

def layers (m h : ℕ) := (m/h+1)/2

def orders (n m : ℕ) := m.divisors.filter fun h =>
  Odd h ∧ Even (layers m h) ∧ 2 ≤ layers m h ∧
    m = (2*layers m h-1)*h ∧ n ≤ layers m h*h+1

def lossAt (n m h : ℕ) := layers m h*h+1-n

def orderClasses (n m h : ℕ) := atOrder (layers m h*h) h (lossAt n m h)

open scoped Classical in
def allClasses (n m : ℕ) := (orders n m).biUnion (orderClasses n m)

variable {P : Finset ℂ} {p : ℂ} {n m h q : ℕ} {C : Set (Finset ℂ)}

theorem layers_eq (hq : 2 ≤ q) (ho : Odd h) (hm : m = (2*q-1)*h) : layers m h = q := by
  rw [layers,hm,Nat.mul_div_cancel _ ho.pos]
  omega

theorem eligible (he : Even q) (hq : 2 ≤ q) (ho : Odd h) (hm : m = (2*q-1)*h)
    (hn : n ≤ q*h+1) : h ∈ orders n m := by
  rw [orders,mem_filter,layers_eq hq ho hm]
  have hpos : 0 < m := by rw [hm];exact Nat.mul_pos (by omega) ho.pos
  exact ⟨Nat.mem_divisors.mpr ⟨by rw [hm];exact dvd_mul_left ..,hpos.ne'⟩,ho,he,hq,hm,hn⟩

theorem eligible_bound (hm : m+5 ≤ 2*n) (hh : h ∈ orders n m) :
    lossAt n m h + n = layers m h*h + 1 ∧ 2*lossAt n m h+3 ≤ h := by
  obtain ⟨_,_,_,hq,he,hn⟩ := mem_filter.mp hh
  rw [Nat.sub_mul,one_mul,mul_assoc] at he
  have hle := Nat.mul_le_mul_right h hq
  unfold lossAt
  omega

theorem allClasses_card (hm : m+5 ≤ 2*n) :
    (allClasses n m).card =  ∑ h ∈ orders n m,
      patternCount (layers m h) * deletionCount (layers m h*h) h (lossAt n m h) := by
  classical
  have hj : (↑(orders n m) : Set ℕ).PairwiseDisjoint (orderClasses n m) := by
    intro h hh k hk hne
    refine disjoint_left.mpr fun C hs hu => ?_
    exact hne (order_unique hs hu (eligible_bound hm hh).2 (eligible_bound hm hk).2).1
  rw [allClasses,card_biUnion hj]
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨_,ho,he,hq,_,_⟩ := mem_filter.mp hh
  exact classes_card he hq ho (eligible_bound hm hh).2

theorem mem_allClasses (hs : InPattern P p q h) (hm : m = (2*q-1)*h) :
    affineClass P ∈ allClasses P.card m := by
  classical
  obtain ⟨he,hq,ho,hn⟩ := hs.parameters
  refine mem_biUnion.mpr ⟨h,eligible he hq ho hm hn,?_⟩
  rw [orderClasses,lossAt,layers_eq hq ho hm]
  exact class_of_pattern hs

theorem allClasses_subset (hm : m+5 ≤ 2*n) :
    (↑(allClasses n m) : Set (Set (Finset ℂ))) ⊆ shapes n m := by
  classical
  intro C hC
  obtain ⟨h,hh,hs⟩ := mem_biUnion.mp hC
  obtain ⟨_,ho,_,_,he,_⟩ := mem_filter.mp hh
  obtain ⟨hc,ht⟩ := eligible_bound hm hh
  rw [he]
  exact order_subset ho hc ht hs

theorem shapes_eq_all (hn : fiveThreshold ≤ n) (hm : m+5 ≤ 2*n) :
    shapes n m = (↑(allClasses n m) : Set (Set (Finset ℂ))) := by
  refine Set.Subset.antisymm ?_ (allClasses_subset hm)
  rintro _ ⟨P,p,rfl,hg,hi,hl,rfl⟩
  obtain ⟨q,h,hs,he⟩ := (cyclic_five_iff hn hm).mp ⟨hg,hi,hl⟩
  exact mem_allClasses hs he

end Phase

open Phase
variable {n m : ℕ}

/-- Computable for every input using only an integer sum over divisors. -/
def lowCount (n m : ℕ) :=
  ∑ h ∈ orders n m, patternCount (layers m h) * deletionCount (layers m h*h) h (lossAt n m h)

/-- Exact number of affine equivalence classes, including zero at impossible values. -/
theorem low_count (hn : 60000 ≤ n) (hm : m+5 ≤ 2*n) :
    (shapes n m).Finite ∧ (shapes n m).ncard = lowCount n m := by
  rw [shapes_eq_all (five_explicit.trans hn) hm,Set.ncard_coe_finset]
  exact ⟨finite_toSet _,allClasses_card hm⟩

/-- The lower bound does not use a large-size assumption. -/
theorem low_models (hm : m+5 ≤ 2*n) :
    ∃ S : Finset (Set (Finset ℂ)), (↑S : Set (Set (Finset ℂ))) ⊆ shapes n m ∧
      S.card = lowCount n m := ⟨_,allClasses_subset hm,allClasses_card hm⟩

end Directions
