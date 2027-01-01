/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGTriangle
public import Lehmer31.ComplexTower.CGTower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Bound the complete direction set including pairs within the triangle. -/

variable {q : ℂ} {n : ℕ} {A : Finset ℂ}

theorem triangle_price (hq : 1<‖q‖) (h₀ : 0∈A) :
    excess A (triangle q) ≤ 1+(A.image (· + 1) \ A).card+(A.image (q * ·) \ A).card := by
  let X := A.image (·+1)
  let Y := A.image (q*·)
  let U := A ∪ X ∪ Y
  let t := slope (-1,1) (apex q)
  let V := insert none (insert t (U.image some))
  have hh (p z : Point) (hp : p∈triangle q) (hz : z∈baseline A) : slope p z ∈ V := by
    obtain ⟨u,hu,he⟩ := slope_cross hq hp hz
    rw [he]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hu))
  have hs : directions (scene A (triangle q)) ⊆ V := by
    intro s hs
    obtain ⟨⟨p,z⟩,hm,rfl⟩ := mem_image.mp hs
    obtain ⟨hp,hz,_⟩ := mem_offDiag.mp hm
    change slope p z ∈ V
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hz with hz|hz
    · obtain ⟨x,_,he⟩ := mem_image.mp hp
      obtain ⟨y,_,he'⟩ := mem_image.mp hz
      change (x,0)=p at he
      change (y,0)=z at he'
      rw [←he,←he']
      simp [slope,V]
    · rw [slope_symm];exact hh z p hz hp
    · exact hh p z hp hz
    rcases slope_external hp hz with h|h|h
    · rw [h];exact mem_insert_self _ _
    · rw [h]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _
        (mem_union_left _ (mem_union_left _ h₀))))
    rw [h];exact mem_insert_of_mem (mem_insert_self _ _)
  have hv : (directions (scene A (triangle q))).card ≤ (A ∪ X ∪ Y).card+1+1 :=
    (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)) _))
  have hX := card_union_le A (X \ A)
  have hY := card_union_le (A ∪ X) (Y \ (A ∪ X))
  rw [union_sdiff_self_eq_union] at hX hY
  have hy : (Y \ (A ∪ X)).card ≤ (Y \ A).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  unfold excess
  change _ ≤ _ + (X \ A).card + (Y \ A).card
  omega

theorem witness (hq : 1<‖q‖) (hn : 2≤n) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ n^3 ≤ A.card ∧ A.card ≤ n*(digits (n^3) q n).card ∧
      n^2*excess A (triangle q) ≤ (n+2)*A.card := by
  obtain ⟨A,h₀,h₁,hl,hu,he⟩ := tower_witness hq hn
  exact ⟨A,h₀,h₁,hl,hu,(Nat.mul_le_mul_left _ (triangle_price hq h₀)).trans he⟩

end ComplexGap

end Directions.Critical
