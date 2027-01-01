/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalAngles

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Decomposing the set by opposite open rays. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def spokeAt (P : Finset ℂ) (i : ℕ) := spoke (value (spokes P) i)

theorem spokeAt_ne (P : Finset ℂ) (i : ℕ) : spokeAt P i ≠ 0 := spoke_ne _

theorem point_cases (hp : p ∈ P) :
    p = 0 ∨ (∃ x ∈ radii P 1, p = x • (1:ℂ)) ∨
      (∃ x ∈ radii P (-1), p = x • (-1:ℂ)) ∨
      ∃ i < (spokes P).card, (∃ x ∈ radii P (spokeAt P i), p = x • spokeAt P i) ∨
        (∃ x ∈ radii P (-(spokeAt P i)), p = x • -(spokeAt P i)) := by
  by_cases he : p.im = 0
  · rcases lt_trichotomy 0 p.re with hl|hl|hl
    · have hh : p = p.re • (1:ℂ) := by apply Complex.ext <;> simp [he]
      exact Or.inr (Or.inl ⟨p.re,(mem_radii one_ne_zero).mpr ⟨hl,hh ▸ hp⟩,hh⟩)
    · exact Or.inl (Complex.ext hl.symm he)
    have hh : p = -p.re • (-1:ℂ) := by apply Complex.ext <;> simp [he]
    exact Or.inr (Or.inr (Or.inl ⟨-p.re,(mem_radii (neg_ne_zero.mpr one_ne_zero)).mpr
      ⟨neg_pos.mpr hl,hh ▸ hp⟩,hh⟩))
  have hmem := mem_spokes hp he
  refine Or.inr (Or.inr (Or.inr ⟨_,idx_lt hmem,?_⟩))
  unfold spokeAt
  rw [idx_value hmem]
  rcases Ne.lt_or_gt he with hl|hl
  · right
    have hh : p = -p.im • -spoke (angle p) := by rw [neg_smul,smul_neg,neg_neg,spoke_angle he]
    exact ⟨_,(mem_radii (neg_ne_zero.mpr (spoke_ne _))).mpr ⟨neg_pos.mpr hl,hh ▸ hp⟩,hh⟩
  exact Or.inl ⟨p.im,(mem_radii (spoke_ne _)).mpr ⟨hl,(spoke_angle he).symm ▸ hp⟩,
    (spoke_angle he).symm⟩

def paired (P : Finset ℂ) (v : ℂ) := rayPts P 0 v ∪ rayPts P 0 (-v)

theorem paired_card (ho : Balanced P 0) (hv : v ≠ 0) :
    (paired P v).card ≤ 2 * (radii P v).card := by
  apply (card_union_le ..).trans
  rw [←ho.opposite _ hv,radii_card P hv,two_mul]

theorem paired_cases (hv : v ≠ 0)
    (h : (∃ x ∈ radii P v, p = x • v) ∨ (∃ x ∈ radii P (-v), p = x • -v)) :
    p ∈ paired P v := by
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · exact mem_union_left _ (mem_rayPts.mpr ⟨radii_mem hv hx,_,radii_pos hv hx,(zero_add _).symm⟩)
  have hv' := neg_ne_zero.mpr hv
  exact mem_union_right _ (mem_rayPts.mpr ⟨radii_mem hv' hx,_,radii_pos hv' hx,(zero_add _).symm⟩)

theorem count_partition (ho : Balanced P 0) :
    P.card ≤ 2 * (radii P 1).card + 2 * ∑ i ∈ range (spokes P).card,
      (radii P (spokeAt P i)).card + 1 := by
  let T := (range (spokes P).card).biUnion fun i => paired P (spokeAt P i)
  have ht : T.card ≤ 2*∑ i ∈ range (spokes P).card, (radii P (spokeAt P i)).card := by
    rw [mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun i _ => paired_card ho (spokeAt_ne _ _))
  have hf : P ⊆ insert 0 (paired P 1 ∪ T) := by
    intro p hp
    rcases point_cases hp with he|hh|hh|⟨i,hi,h⟩
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_union_left _ (paired_cases one_ne_zero (Or.inl hh)))
    · exact mem_insert_of_mem (mem_union_left _ (paired_cases one_ne_zero (Or.inr hh)))
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_range.mpr hi,paired_cases (spokeAt_ne _ _) h⟩))
  exact (card_le_card hf).trans ((card_insert_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add (paired_card ho one_ne_zero) ht)) _))

end Directions.Critical
