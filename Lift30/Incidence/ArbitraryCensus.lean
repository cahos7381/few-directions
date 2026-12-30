/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryFamily
public import Lift30.Incidence.ArbitrarySpectrum

/-!
# The number of affine classes at the first exceptional count
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Literal

namespace Wheel.Census

/-- The collection counted here has one element for each affine class
of extremal sets with cardinality n and line cap B. -/
def exceptions (B n : ℕ) : Set Class :=
  {X | ∃ P : Finset ℂ, P.card=n ∧ LineBound P B ∧ ¬EllipseOrCentre P ∧
    (slopes P).card+threshold B n=2*n+1 ∧ X=affineClass P}

def list (w : ℂ) (B n h : ℕ) : Finset Class :=
  (indices B n h).biUnion (family w B n h)

/-- The formula includes zero when the congruences fail. -/
def total (B n : ℕ) : ℕ :=
  let h := n-2-n%2
  if Admissible B n then radialCount B n h * placeCount B n h else 0

variable {w : ℂ} {B n h : ℕ} {X : Class}

namespace Plan
variable (a : Plan w B n h)
include a

theorem list_count : (list w B n h).card = radialCount B n h * placeCount B n h := by
  rw [list,card_biUnion a.families_disjoint]
  calc
    _ = ∑ _ ∈ indices B n h, placeCount B n h :=
      sum_congr rfl (fun _ hi => a.family_count hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul,count_indices];rfl

theorem list_iff : X ∈ list w B n h ↔
    ∃ P : Finset ℂ, P.card=n ∧ Canonical P B ∧ X=affineClass P := by
  rw [list,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hX⟩
    obtain ⟨P,v,hp,hm,rfl⟩ := a.family_placed hi hX
    exact ⟨P,hp,⟨h,_,v,hm⟩,rfl⟩
  rintro ⟨P,hp,⟨d,p,v,hm⟩,rfl⟩
  have hd : d=h := by have := v.size_eq;have := a.size;omega
  subst d
  exact a.complete v hm hp

theorem list_sub : (↑(list w B n h) : Set Class) ⊆ exceptions B n := by
  intro X hX
  obtain ⟨P,hp,hc,rfl⟩ := a.list_iff.mp hX
  obtain ⟨he,hm,hb⟩ := hc.extreme
  exact ⟨P,hp,hb a.cap,he,by rwa [card_slopes,←hp],rfl⟩

end Plan

theorem plan_of_admissible (hw : IsPrimitiveRoot w 60) (hb : 3 ≤ B)
    (hn : 12 ≤ n) (ha : Admissible B n) : Plan w B n (n-2-n%2) := by
  obtain ⟨k,hk,ho⟩ := admissible_iff.mp ha
  exact ⟨hw,hb,by omega,by omega,⟨k,by omega⟩,fun h => ⟨k,by omega,ho h⟩⟩

theorem eventually_list (B : ℕ) (hB : 3 ≤ B) (hw : IsPrimitiveRoot w 60) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 12 ≤ n ∧
      exceptions B n = ↑(if Admissible B n then list w B n (n-2-n%2) else ∅) := by
  obtain ⟨N,hN⟩ := bounded_wheel_classification B hB
  refine ⟨N+12,?_⟩
  intro n hn
  refine ⟨by omega,Set.Subset.antisymm ?_ ?_⟩
  · rintro X ⟨P,hp,hb,he,hm,rfl⟩
    obtain ⟨F,hc⟩ := (hN P (by omega)).mp ⟨hb,he,by rw [hp];exact hm.le⟩
    have ht : (P.image F).card=n := (card_image_of_injective _ F.injective).trans hp
    have ha := hc.admissible
    rw [ht] at ha
    have a := plan_of_admissible hw hB (by omega) ha
    rw [ite_eq_left ha]
    exact a.list_iff.mpr ⟨P.image F,ht,hc,affineClass_eq_iff.mpr ⟨F,rfl⟩⟩
  split
  · rename_i ha
    exact (plan_of_admissible hw hB (by omega) ha).list_sub
  simp

end Wheel.Census

/-- Exact number of affine classes at the first exceptional count,
for every fixed line cap at least three and all sufficiently large orders. -/
theorem bounded_wheel_classes (B : ℕ) (hB : 3 ≤ B) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Wheel.Census.exceptions B n).Finite ∧
      (Wheel.Census.exceptions B n).ncard = Wheel.Census.total B n := by
  have hw := Apex.edge_root (show 0<60 by decide)
  obtain ⟨N,hN⟩ := Wheel.Census.eventually_list B hB hw
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hn',he⟩ := hN n hn
  rw [he]
  refine ⟨Finset.finite_toSet _,?_⟩
  rw [Set.ncard_coe_finset]
  by_cases ha : Wheel.Admissible B n
  · rw [ite_eq_left ha]
    have a := Wheel.Census.plan_of_admissible hw hB hn' ha
    simpa only [Wheel.Census.total,ite_eq_left ha] using a.list_count
  simp [Wheel.Census.total,ha]

end Directions.BandGap.Lift

