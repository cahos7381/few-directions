module

public import Directions.NearMinimum.PhaseMobius
public import Directions.NearMinimum.PhaseBurnside
public import Directions.Occupancy.AllModels

/-!
# All classes at a prescribed polygon order

The families of deletion classes for different templates are disjoint.
The size of the union is the product of the primitive pattern count
and the number of deletion orbits per pattern.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {N M n q h k t u : ℕ} {P S B : Finset ℂ} {p : ℂ} {C : Set (Finset ℂ)}

open scoped Classical in
def atOrder (N h t : ℕ) : Finset (Set (Finset ℂ)) :=
  (templates N h).biUnion (fun S => classes S t)

theorem mem_atOrder :
    C ∈ atOrder N h t ↔ ∃ S D, Template S N h ∧ D ⊆ S ∧ D.card = t ∧ classOf S D = C := by
  classical
  simp only [atOrder,mem_biUnion,mem_templates,mem_classes]
  constructor
  · rintro ⟨S,hS,D,hd,ht,hc⟩
    exact ⟨S,D,hS,hd,ht,hc⟩
  rintro ⟨S,D,hS,hd,ht,hc⟩
  exact ⟨S,hS,D,hd,ht,hc⟩

theorem order_unique (hs : C ∈ atOrder N h t) (hu : C ∈ atOrder M k u)
    (ht : 2*t+3 ≤ h) (hv : 2*u+3 ≤ k) : h = k ∧ N = M := by
  obtain ⟨S,D,hS,hd,hc,rfl⟩ := mem_atOrder.mp hs
  obtain ⟨T,E,hT,he,he',ha⟩ := mem_atOrder.mp hu
  obtain ⟨hh,hn,_⟩ := hS.distinct hT hd he (by omega) (by omega) ha.symm
  exact ⟨hh,hn⟩

theorem classes_card (he : Even q) (hq : 2 ≤ q) (ho : Odd h) (ht : 2*t+3 ≤ h) :
    (atOrder (q*h) h t).card = patternCount q * deletionCount (q*h) h t := by
  classical
  have hp : 0 < q*h := Nat.mul_pos (by omega) ho.pos
  have hj : (↑(templates (q*h) h) : Set (Finset ℂ)).PairwiseDisjoint (fun S => classes S t) := by
    intro S hS T hT hne
    refine disjoint_left.mpr fun C hs hu => ?_
    obtain ⟨D,hd,hc,rfl⟩ := mem_classes.mp hs
    obtain ⟨E,he,he',ha⟩ := mem_classes.mp hu
    exact hne ((mem_templates.mp hS).distinct (mem_templates.mp hT) hd he
      (by omega) (by omega) ha.symm).2.2
  have hv : (templates (q*h) h).card = patternCount q :=
    order_count he hq (target_pow hp) ho
  rw [atOrder,card_biUnion hj,← hv]
  exact sum_const_nat fun _ hs => (mem_templates.mp hs).count_classes ht

theorem Fits.class_mem (hb : Fits B S q h) :
    affineClass (insert 0 B) ∈ atOrder (q*h) h (q*h+1-(insert 0 B : Finset ℂ).card) := by
  obtain ⟨F,h0,hT⟩ := hb.template
  refine mem_atOrder.mpr ⟨_,(lift h S \ B).image F,hT,image_mono _ sdiff_subset,?_,?_⟩
  · rw [card_image_of_injective _ F.injective,← hb.points]
    omega
  rw [classOf,trimmed,image_sdiff _ _ F.injective,
    Finset.sdiff_sdiff_eq_self (image_mono _ hb.sub),← h0,← image_insert,affineClass_image,h0]

theorem class_of_pattern (hs : InPattern P p q h) :
    affineClass P ∈ atOrder (q*h) h (q*h+1-P.card) := by
  obtain ⟨F,B,S,_,he,hb⟩ := hs
  have h := hb.class_mem
  rwa [← he,card_image_of_injective _ F.injective,affineClass_image] at h

theorem order_subset (ho : Odd h) (hc : t+n = q*h+1) (ht : 2*t+3 ≤ h) :
    (↑(atOrder (q*h) h t) : Set (Set (Finset ℂ))) ⊆ shapes n ((2*q-1)*h) := by
  intro C hC
  obtain ⟨S,D,hS,hd,hc',rfl⟩ := mem_atOrder.mp hC
  obtain ⟨T,hf⟩ := hS.fits hd (by omega)
  rw [Nat.mul_div_cancel _ ho.pos] at hf
  refine ⟨_,0,?_,hf.general,hf.interior,hf.count,rfl⟩
  have he := card_sdiff_add_card_eq_card hd
  rw [hS.size] at he
  rw [card_insert_of_notMem hf.zero]
  omega

end Phase

end Directions
