module

public import Directions.Occupancy.ViewBridge
public import Directions.Occupancy.Filling
public import Directions.Occupancy.Statement

/-!
# At most two points off a conic for a sublinear convex subset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P V : Finset ℂ}

theorem Views.circle (P : Finset ℂ) : OnConic (onCircle P) := by
  refine ⟨1,0,1,0,0,-1,Or.inl one_ne_zero,fun x hx => ?_⟩
  have h := normSq_eq_norm_sq x
  rw [onCircle_unit P x hx,normSq_apply,one_pow] at h
  linear_combination h

theorem Alternatives.two (h : Alternatives P) (hg : General P) :
    ∃ A ⊆ P, OnConic A ∧ P.card ≤ A.card+2 := by
  rcases h with h|h|h|⟨p,j,ho⟩
  · refine ⟨onCircle P,filter_subset ..,Views.circle _,?_⟩
    have hs : P ⊆ insert 0 (onCircle P) := by
      intro x hx
      exact mem_insert.mpr ((h x hx).imp_right fun hu => mem_filter.mpr ⟨hx,hu⟩)
    have := (card_le_card hs).trans (card_insert_le ..)
    omega
  · refine ⟨P,Subset.refl _,⟨1,0,0,0,-1,0,Or.inl one_ne_zero,?_⟩,by omega⟩
    intro x hx
    have he : x.im = x.re^2 := h x hx
    linear_combination -he
  · refine ⟨P.erase 0,erase_subset ..,⟨0,1,0,0,0,-1,Or.inr (Or.inl one_ne_zero),?_⟩,?_⟩
    · intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      have he : x.re*x.im = 1 := (h x hx).resolve_left hne
      linear_combination he
    rw [card_erase_eq_ite]
    split <;> omega
  refine ⟨onCircle P,filter_subset ..,Views.circle _,?_⟩
  by_cases ht : -p ∈ P
  · exact ho.size_nonzero (Filling.no_centre hg ho.mem ht ho.nz)
  have hb : P \ onCircle P ⊆ {0,p} := by
    intro x hx
    have h := ho.other hx
    simp only [mem_insert,mem_singleton] at h ⊢
    exact h.imp_right fun h' => h'.resolve_right fun e => ht (e ▸ (mem_sdiff.mp hx).1)
  have := (card_le_card hb).trans card_le_two
  have := card_sdiff_add_card_eq_card (show onCircle P ⊆ P from filter_subset ..)
  omega

theorem conic_fourth (hg : General P) (hn : 0 < P.card) (hm : (lines P).card ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ht : 10^15*P.card^3 ≤ V.card^4) :
    ∃ A ⊆ P, OnConic A ∧ P.card ≤ A.card+2 := by
  obtain ⟨C,hc,hl,ha⟩ := convex_power (card_le_card hs) hn ht
  obtain ⟨F,hF⟩ := alternatives hc hl hg hm hs hv ha
  obtain ⟨A,hA,hq,he⟩ := hF.two (hg.image_affine F)
  refine ⟨A.image F.symm,?_,hq.image_affine F.symm,?_⟩
  · have := image_mono F.symm hA
    rwa [image_affine_symm] at this
  rwa [card_image_of_injective _ F.symm.injective,←card_image_of_injective P F.injective]

/-- Direct formulation with a convex subset of order n^(3/4).
The subset need not be made of vertices of the entire configuration. -/
theorem direction_conic_fourth {P V : Finset ℂ} (hn : 0 < P.card) (hs : V ⊆ P)
    (hg : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({x,y,z} : Set ℂ))
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 10^15*P.card^3 ≤ V.card^4)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ 2*P.card) :
    ∃ A ⊆ P, P.card ≤ A.card+2 ∧ ∃ a b c d e f : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  obtain ⟨A,hA,hq,he⟩ := conic_fourth hg hn hm hs hv ht
  exact ⟨A,hA,he,hq⟩

end Directions
