/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGTriangle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The triangle price in terms of the joint exit set for any nonzero multiplier. -/

namespace ComplexGap

variable {q : ℂ} {A : Finset ℂ} {p z : Point}

theorem slope_cross_any (hq : q≠0) (hz : z∈triangle q) (hp : p∈baseline A) :
    ∃ t ∈ A ∪ A.image (·+1) ∪ A.image (q*·), slope z p = some t := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  simp only [triangle,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨x,mem_union_left _ (mem_union_left _ hx),by simp [slope]⟩
  · exact ⟨x+1,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx)),by simp [slope]⟩
  exact ⟨q*x,mem_union_right _ (mem_image_of_mem _ hx),by simp [slope,apex,hq,mul_comm]⟩

theorem triangle_upper_cover (hq : q≠0) (h₀ : 0∈A) :
    directions (scene A (triangle q)) ⊆ insert none
      (insert (slope (-1,1) (apex q)) ((A ∪ A.image (·+1) ∪ A.image (q*·)).image some)) := by
  let X := A.image (·+1)
  let Y := A.image (q*·)
  let U := A ∪ X ∪ Y
  let t := slope (-1,1) (apex q)
  let V := insert none (insert t (U.image some))
  have hh (p z : Point) (hp : p∈triangle q) (hz : z∈baseline A) : slope p z ∈ V := by
    obtain ⟨u,hu,he⟩ := slope_cross_any hq hp hz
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
  exact hs

theorem triangle_joint_price (hq : q≠0) (h₀ : 0∈A) :
    excess A (triangle q) ≤ 1+((A.image (·+1) \ A) ∪ (A.image (q*·) \ A)).card := by
  have hv : (directions (scene A (triangle q))).card ≤
      (A ∪ A.image (·+1) ∪ A.image (q*·)).card+1+1 :=
    (card_le_card (triangle_upper_cover hq h₀)).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)) _))
  have he := card_union_le A ((A.image (·+1) \ A) ∪ (A.image (q*·) \ A))
  rw [←union_sdiff_distrib,union_sdiff_self_eq_union,←union_assoc] at he
  rw [←union_sdiff_distrib]
  unfold excess
  omega

theorem triangle_price_any (hq : q≠0) (h₀ : 0∈A) :
    excess A (triangle q) ≤ 1+(A.image (·+1) \ A).card+(A.image (q*·) \ A).card := by
  rw [add_assoc]
  exact (triangle_joint_price hq h₀).trans (Nat.add_le_add_left (card_union_le _ _) _)

end ComplexGap

end Directions.Critical
