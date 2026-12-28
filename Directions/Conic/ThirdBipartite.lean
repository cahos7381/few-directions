module

public import Directions.Occupancy.ThirdCross
public import Directions.Conic.ThirdBound
public import Directions.Occupancy.Fresh

/-!
# Directions from a convex set to an arbitrary second set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Third

open Views Corners

variable {P V S O : Finset ℂ} {x y z : ℂ} {b : ℕ}

theorem cross_lower (hg : General V) (hv : 2 ≤ V.card) (ho : O.Nonempty) :
    V.card ≤ 2*(crossCodes V O).card := by
  obtain ⟨p,hp⟩ := ho
  have hs : (V.erase p).image (fan p) ⊆ crossCodes V O := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact mem_cross.mpr ⟨_,(mem_erase.mp hx).2,_,hp,(mem_erase.mp hx).1,rfl⟩
  have hc := card_le_card hs
  by_cases he : p ∈ V
  · rw [card_image_of_injOn (hg.fan_injective he (erase_subset ..) (notMem_erase _ _))] at hc
    have := card_erase_add_one he
    omega
  rw [erase_eq_of_notMem he] at hc
  refine le_trans (card_le_mul_card_image (f := fan p) V 2 ?_) (Nat.mul_le_mul_left _ hc)
  intro d _
  refine (card_le_card ?_).trans (hg.fibre_le_two p d)
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun he' => he (he'.symm ▸ hx),hh⟩

theorem bipartite (hv : ∀ x ∈ V, Vertex V x) (hl : 200 ≤ V.card)
    (hc : ∀ A ⊆ O, OnConic A → A.card ≤ b) :
    V.card^3*O.card^2 ≤ 500*(crossCodes V O).card^3*(2*O.card+V.card*b) := by
  rcases O.eq_empty_or_nonempty with rfl|ho
  · simp
  have hg := convex_general hv
  obtain ⟨F,hF⟩ := shear_separates (V ∪ O)
  rw [image_union] at hF
  have hv' : ∀ x ∈ V.image F, Vertex (V.image F) x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hv y hy).image_affine F
  have h₁ := card_image_of_injective V F.injective
  obtain ⟨S,hS,hcard,⟨g⟩⟩ := polygon (hg.image_affine F) hv'
    (hF.mono (coe_subset.mpr subset_union_left)) (by omega)
  obtain ⟨a⟩ := board g hS hF
  have h₃ : ∀ A ⊆ O.image F, OnConic A → A.card ≤ b := by
    intro A hA h
    have hh := image_mono F.symm hA
    rw [image_affine_symm] at hh
    rw [←card_image_of_injective A F.symm.injective]
    exact hc _ hh (h.image_affine F.symm)
  have hh := scene a (Subset.refl _) hl (hcard.trans h₁)
    (cross_lower hg (by omega) ho) (card_image_le.trans_eq (affine_cross F V O)) h₃
  rwa [card_image_of_injective _ F.injective] at hh


theorem bounded {m : ℕ} (hv : ∀ x ∈ V, Vertex V x) (hl : 200 ≤ V.card)
    (hm : (crossCodes V O).card ≤ m)
    (hc : ∀ A ⊆ O, OnConic A → A.card ≤ b) :
    V.card^3*O.card^2 ≤ 500*m^3*(2*O.card+V.card*b) :=
  (bipartite hv hl hc).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hm 3)))

theorem observer {m : ℕ} (hv : ∀ x ∈ V, Vertex V x) (hl : 200 ≤ V.card)
    (hm : (crossCodes V O).card ≤ m) (ht : 2000*m^3 ≤ V.card^3*O.card) :
    ∃ A ⊆ O, OnConic A ∧ V.card^2*O.card^2 ≤ 1000*m^3*A.card := by
  obtain ⟨A,hA,he,h⟩ := maximum O
  refine ⟨A,hA,he,?_⟩
  have ha := bounded hv hl hm h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < V.card by omega)
  linarith only [ha,Nat.mul_le_mul_right O.card ht]

theorem sparse (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (hl : 200 ≤ V.card)
    (h : ∀ A ⊆ P, OnConic A → A.card ≤ b) :
    V.card^3*P.card ≤ 500*(2+b)*(lines P).card^3 := by
  have ha := bounded hv hl (cross_le hs (Subset.refl _)) h
  have h₁ := Nat.mul_le_mul_right (b*(lines P).card^3) (card_le_card hs)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card by have := card_le_card hs;omega)
  linarith only [ha,h₁]

theorem linear_size {D n v : ℕ} (hd : 0 < D) (hn : 0 < n) (hv : v ≤ n)
    (ht : 2000*D^3*n^2 ≤ v^3) : 200 ≤ v := by
  have he := Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left 2000 (Nat.one_le_pow 3 D hd))
  have hh := Nat.mul_le_mul_left v (Nat.pow_le_pow_left hv 2)
  have h₀ : 2000*n^2 ≤ v*n^2 := by linarith only [he,ht,hh]
  have := Nat.le_of_mul_le_mul_right h₀ (by positivity)
  omega

end Third

end Directions
