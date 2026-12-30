module

public import Directions.NearMinimum.HullSpectrum

/-!
# Exact minimum and affine minimizer counts from 2500 points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {n h t : ℕ}

open Symmetry

open scoped Classical in
theorem minimizing_shapes (hn : 2500 ≤ n) (ht : t+n = 2*orderFor n+1) :
    shapes n (6*(n/4)+3) =
      ↑((powersetCard t (rim (orderFor n))).image (shapeOf (orderFor n))) := by
  have ho := orderFor_odd n
  have hb := orderFor_bounds n
  ext C
  constructor
  · rintro ⟨P,p,rfl,hg,hi,hl,rfl⟩
    obtain ⟨F,hf,hs⟩ := (equality hn hg hi).mp hl
    have hp : 0 ∈ P.image F := hf ▸ mem_image_of_mem F hi.1
    let D := model (orderFor P.card) \ P.image F
    have hd : D ⊆ rim (orderFor P.card) := fun x hx =>
      (mem_insert.mp (mem_sdiff.mp hx).1).resolve_left
        (by rintro rfl; exact (mem_sdiff.mp hx).2 hp)
    have heq : deletion (orderFor P.card) D = P.image F := Finset.sdiff_sdiff_eq_self hs
    have hcard := card_deletion ho hd
    rw [heq,card_image_of_injective _ F.injective] at hcard
    exact mem_image.mpr ⟨D,mem_powersetCard.mpr ⟨hd,by omega⟩,by
      rw [shapeOf,heq,affineClass_image]⟩
  intro hc
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hc
  obtain ⟨hs,hd⟩ := mem_powersetCard.mp hd
  obtain ⟨hg,hi,hl,_⟩ := deletion_admissible (by omega) ho hs (by omega)
  have he := card_deletion ho hs
  exact ⟨_,0,by omega,hg,hi,by rw [hl];unfold orderFor;omega,rfl⟩

theorem minimum_identity (hn : 2500 ≤ n) (ht : t+n = 2*orderFor n+1) :
    minimizerCount n * (2*orderFor n) =
      cyclicContribution (orderFor n) t + reflectionContribution (orderFor n) t := by
  classical
  have hb := orderFor_bounds n
  have ho := orderFor_odd n
  rw [minimizerCount,minimizing_shapes hn ht,Set.ncard_coe_finset,burnside (by omega) ho
    (by omega),fixed_total ho,cyclic_eq ho.pos,reflection_eq]

theorem minimum_count (hn : 2500 ≤ n) :
    let h := orderFor n
    minimizerCount n = if n%4 = 0 then ((2*h-1)*(h-1)+if 3 ∣ h then 2 else 0)/3
      else if n%4 = 1 then (3*h-1)/2 else 1 := by
  have ho := orderFor_odd n
  have hp := ho.pos
  have h1 : 0 < 2 * orderFor n := by omega
  dsimp
  split
  · have he := minimum_identity (t := 3) hn (by unfold orderFor;omega)
    rw [contribution_three] at he
    exact count_three_simplify hp he
  split
  · have he := minimum_identity (t := 2) hn (by unfold orderFor;omega)
    rw [contribution_two ho] at he
    exact count_two_simplify hp he
  apply Nat.mul_right_cancel h1
  by_cases h : n%4 = 2
  · rw [minimum_identity (t := 1) hn (by unfold orderFor;omega),contribution_one,one_mul]
  rw [minimum_identity (t := 0) hn (by unfold orderFor;omega),contribution_zero,one_mul]

end Corners

/-- No prior curve assumption. Opposite rays are counted as the same direction. -/
theorem direction_minimum {n : ℕ} (hn : 2500 ≤ n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m}
      (6*(n/4)+3) := by
  rw [literal_spectrum]
  exact Corners.minimum hn

/-- The low arithmetic spectrum and the finite class count at the same threshold. -/
theorem direction_range {n m : ℕ}
    (h : (2500 ≤ n ∧ 2*m ≤ 3*n+6) ∨ (16000 ≤ n ∧ 4*m ≤ 7*n)) :
    (m ∈ spectrum n ↔ Odd m ∧
      ∃ q, Nat.Prime q ∧ q%4 = 3 ∧ q ∣ m ∧ 2*n ≤ m + m/q + 2) ∧
    (shapes n m).Finite ∧ (shapes n m).ncard = lowCount n m :=
  ⟨Corners.spectrum_range h,Corners.class_range h⟩

end Directions
