module

public import Lift30.Background.Structure.DenseClasses
public import Directions.NearMinimum.ViewTwo

/-!
# A convex subset of order n^(5/7) and the entire direction spectrum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {P V : Finset ℂ} {n k m : ℕ}

theorem conic_seventh (hg : General P) (hn : 0 < P.card) (hm : (lines P).card ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ht : 10^30*P.card^5 ≤ V.card^7) :
    ∃ A ⊆ P, OnConic A ∧ P.card ≤ A.card+2 := by
  obtain ⟨C,hc,hl,ha⟩ := convex_seventh (card_le_card hs) hn ht
  obtain ⟨F,hF⟩ := alternatives hc hl hg hm hs hv ha
  obtain ⟨A,hA,hq,he⟩ := hF.two (hg.image_affine F)
  refine ⟨A.image F.symm,?_,hq.image_affine F.symm,?_⟩
  · have := image_mono F.symm hA
    rwa [image_affine_symm] at this
  rwa [card_image_of_injective _ F.symm.injective,←card_image_of_injective P F.injective]

/-- Direct formulation with a convex subset of order n^(5/7).
The subset need not be made of vertices of the entire configuration. -/
theorem direction_conic_seventh {P V : Finset ℂ} (hn : 0 < P.card) (hs : V ⊆ P)
    (hg : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({x,y,z} : Set ℂ))
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 10^30*P.card^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ 2*P.card) :
    ∃ A ⊆ P, P.card ≤ A.card+2 ∧ ∃ a b c d e f : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  obtain ⟨A,hA,hq,he⟩ := conic_seventh hg hn hm hs hv ht
  exact ⟨A,hA,he,hq⟩


theorem hull_seventh (hn : 0 < n) (hh : 10^30*n^5 ≤ (n-k)^7) :
    ∃ C : ℕ, 0 < C ∧ sevenThreshold C ≤ n ∧ n ≤ C*(n-k) :=
  convex_seventh (Nat.sub_le ..) hn hh

/-- The hull fraction may decay as a power of n. -/
theorem direction_full_seventh (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^30*n^5 ≤ (n-k)^7) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    (m+6 = 2*n ∧ Even n ∧ 4 ∣ k ∧ ¬(k%12 = 4 ∧ n = 2*k+6)) ∨
    (m+4 = 2*n ∧ (if 2*k+4 ≤ n then (Even n ∨
      (k%4 ≠ 1 ∧ ¬(k%12 = 2 ∧ n = 4*k+5) ∧ ¬(k%12 = 3 ∧ n = 2*k+7)) ∨
      (k%12 = 1 ∧ n = 4*k+7)) else
        (Even n ∧ Even k) ∨ (Odd n ∧ (k%4 = 0 ∨ k%4 = 3)))) ∨
    (m+3 = 2*n ∧ (2*k+3 ≤ n ∨ Even n ∧ Even k)) ∨
    (2*n ≤ m+2 ∧ m ≤ n.choose 2) := by
  obtain ⟨_,hc,hl,ha⟩ := hull_seventh hn hh
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact dense_spectrum hc hl hi ha

theorem direction_minimum_seventh (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^30*n^5 ≤ (n-k)^7) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m} (denseValue n k) := by
  obtain ⟨_,hc,hl,ha⟩ := hull_seventh hn hh
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact dense_minimum hc hl hi ha

theorem direction_class_seventh (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^30*n^5 ≤ (n-k)^7) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = denseCard n k m := by
  obtain ⟨_,hc,hl,ha⟩ := hull_seventh hn hh
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact dense_count hc hl hi ha

theorem direction_two_seventh (hn : 0 < n) (hi : 2 ≤ k) (hh : 10^30*n^5 ≤ (n-k)^7)
    (he : Even n) (ho : Odd k) (hk : n ≤ 2*k) :
    (multiClasses n k (2*n-2)).Finite ∧ (multiClasses n k (2*n-2)).ncard = Polar.census n k ∧
      0 < Polar.census n k ∧ Polar.census n k ≤ n^3+n^2 := by
  obtain ⟨_,hc,hl,ha⟩ := hull_seventh hn hh
  obtain ⟨hf,hs⟩ := Polar.exact hc hl hi ha ⟨he,ho,hk⟩
  refine ⟨hf,hs,?_,Polar.census_le hn k⟩
  have ht := (sevenThreshold_large hc).trans hl
  obtain ⟨P,hP,hg,hk,hm⟩ := two_below (by omega) (Hidden.hull_six hc hl ha)
  rw [←hs]
  exact (Set.ncard_pos hf).mpr ⟨_,P,hg,hP,hk,hm,rfl⟩

end Directions
