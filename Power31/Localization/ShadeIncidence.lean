/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeDark

/-!
# Only boundedly many dense general-position traces in one rank box
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


variable {Z : Finset (Finset ℂ)}

def thick (P U : Finset ℂ) (S C : ℕ) :=
  P.powerset.filter fun X => Full P X ∧ General X ∧ S ≤ C*(U ∩ X).card

theorem in_thick : X ∈ thick P U S C ↔ Full P X ∧ General X ∧ S ≤ C*(U ∩ X).card := by
  rw [thick,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_powerset.mpr h.1.sub,h⟩⟩

def exclusive (Z : Finset (Finset ℂ)) (U X : Finset ℂ) :=
  (U ∩ X).filter fun x => ∀ Y ∈ Z, x ∈ Y → X = Y

theorem exclusive_sum (Z : Finset (Finset ℂ)) (U : Finset ℂ) :
    ∑ X ∈ Z, (exclusive Z U X).card ≤ U.card := by
  have hd : Set.PairwiseDisjoint (↑Z) (exclusive Z U) := by
    intro X _ Y hy hn
    exact disjoint_left.mpr fun x hx hy' => hn
      ((mem_filter.mp hx).2 Y hy (mem_inter.mp (mem_filter.mp hy').1).2)
  rw [←card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr fun _ _ => (filter_subset ..).trans inter_subset_left)

theorem crowd (hz : Z ⊆ thick P U S C) (hx : X ∈ Z) :
    (U ∩ X).card ≤ (exclusive Z U X).card + 4*Z.card := by
  let W := (Z.erase X).biUnion fun Y => X ∩ Y
  have h₁ : U ∩ X ⊆ exclusive Z U X ∪ W := by
    intro x h
    by_cases hh : ∀ Y ∈ Z, x ∈ Y → X = Y
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hh⟩)
    push Not at hh
    obtain ⟨Y,hy,hy',hn⟩ := hh
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨Y,mem_erase.mpr ⟨hn.symm,hy⟩,mem_inter.mpr ⟨(mem_inter.mp h).2,hy'⟩⟩)
  have h₂ (Y) (hy : Y ∈ Z.erase X) : (X ∩ Y).card ≤ 4 := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨hf,hg,_⟩ := in_thick.mp (hz hx)
    obtain ⟨hf',hg',_⟩ := in_thick.mp (hz hy)
    exact le_of_not_gt fun h => hne (CapMarks.full_same hf hf' hg hg' h).symm
  apply (card_le_card h₁).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ 4 h₂).trans
  rw [smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card (erase_subset ..))

theorem thick_bound (hu : U.card ≤ D*S) (hs : 2*(C*(4*(2*C*D+1))) < S) :
    (thick P U S C).card ≤ 2*C*D := by
  by_contra! h
  obtain ⟨Z,hz,hn⟩ := exists_subset_card_eq (show 2*C*D+1 ≤ (thick P U S C).card from h)
  have hp : 0 < S := by omega
  have h₀ (X) (hx : X ∈ Z) : S ≤ 2*C*(exclusive Z U X).card := by
    have hh := (in_thick.mp (hz hx)).2.2.trans (Nat.mul_le_mul_left C (crowd hz hx))
    rw [mul_add,hn] at hh
    rw [mul_assoc]
    omega
  have hh := sum_le_sum h₀
  rw [sum_const,smul_eq_mul,hn,←mul_sum] at hh
  have h' := hh.trans (Nat.mul_le_mul_left _ ((exclusive_sum Z U).trans hu))
  rw [←mul_assoc] at h'
  exact (Nat.lt_succ_self _).not_ge (Nat.le_of_mul_le_mul_right h' hp)

end Directions.BandGap.Lift.Shelves
