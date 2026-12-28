module

public import Directions.Conic.LinearCentre
public import Directions.Conic.Third

/-!
# Sharp linear rigidity in the presence of collinear triples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P V O : Finset ℂ} {n D : ℕ}

/-- A conic common to two sets, using only directions from V to O. -/
theorem direction_cross_majority (hd : 0 < D) (hn : 0 < O.card) (hs : V.card ≤ O.card)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*D^9*O.card^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ 2*D*O.card) :
    ∃ A ⊆ O, ∃ W ⊆ V, 2*O.card ≤ 3*A.card ∧ V.card ≤ 4*W.card ∧
      (∀ x ∈ A ∪ W, ∀ y ∈ A ∪ W, ∀ z ∈ A ∪ W, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A ∪ W, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  change {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
  rw [Third.card_cross] at hm
  obtain ⟨A,hA,W,hW,hg,hq,hw,ha⟩ := Views.two_thirds_cross hd hn hm hs hv ht
  exact ⟨A,hA,W,hW,ha,hw,hg,hq⟩

/-- An arbitrary set with few directions and a sufficiently large subset
in convex position has at most 2D−1 exceptions to a single conic. -/
theorem direction_conic_arbitrary (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card) :
    ∃ A ⊆ P, P.card ≤ A.card+(2*D-1) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) ∧
      ∀ U ⊆ P, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ U, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
        2*D+3 < U.card → U ⊆ A := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  obtain ⟨A,hA,hg,he,ha,h⟩ := LinearBound.arbitrary hd hs hv hn hm ht
  exact ⟨A,hA,by omega,hg,he,h⟩

/-- Equality forces both the centre and a centrally symmetric set of
exceptions. The case of a parabola is excluded. -/
theorem direction_conic_arbitrary_equality (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card)
    (he : ∀ A ⊆ P, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
        A.card+(2*D-1) ≤ P.card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (E : Finset ℂ), E ⊆ P.image F ∧ E.card = 2*D-1 ∧
      0 ∈ E ∧ (∀ x ∈ E, -x ∈ E) ∧
      ((∀ x ∈ P.image F, x ∉ E ↔ ‖x‖ = 1) ∨
       (∀ x ∈ P.image F, x ∉ E ↔ x.re*x.im = 1)) := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  obtain ⟨F,f,B,h⟩ := LinearBound.principal hd hs hv hn hm ht
  have hs' := image_mono F.symm h.sub
  rw [image_affine_symm] at hs'
  have hc := he _ hs' (h.conic.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective,←card_image_of_injective P F.injective] at hc
  have hl : B.card+2*(D-1)+1 ≤ (P.image F).card := by omega
  obtain ⟨hz,hb,_⟩ := h.full hl
  refine ⟨F,P.image F \ B,sdiff_subset,?_,hz,hb,?_⟩
  · rw [card_sdiff_of_subset h.sub]
    have := h.bound
    omega
  have hab (x) (hx : x ∈ P.image F) : x ∉ P.image F \ B ↔ f x := by
    simp only [mem_sdiff,hx,true_and,not_not]
    exact ⟨h.onCurve x,fun ht => by_contra fun hn => h.offCurve x (mem_sdiff.mpr ⟨hx,hn⟩) ht⟩
  rcases h.centered hl with rfl|rfl
  · exact Or.inl hab
  exact Or.inr hab

/-- Equality occurs for every sufficiently large n, with all exceptional
points interior. -/
theorem direction_conic_arbitrary_sharp (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ n)
    (ht : 10^30*((D+1)/2)^9 ≤ n^2) :
    ∃ (P V : Finset ℂ) (m : ℕ), P.card = n ∧ V ⊆ P ∧ V.card+(2*D-1) = n ∧
      (∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) ∧
      7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7 ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = 2*D-1 ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      m+D^2+D*(n%2) = D*n+1 ∧ m ≤ D*n ∧ (∀ x ∈ V, ‖x‖ = 1) ∧
      ∀ A ⊆ P, V.card ≤ A.card → (∃ a b c d e f : ℝ,
        (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) → A = V := by
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 1 ≤ 7)
  rw [pow_one] at h₁
  obtain ⟨P,A,m,h,he,hm⟩ := LinearBound.centred hd (by omega : 4*D+3 ≤ n)
  rw [show 2*D-1 = 2*(D-1)+1 by omega]
  refine ⟨P,A,m,h.size,h.sub,h.hull,h.vertex,
    LinearBound.enough hd hn ht h.hull.ge,?_,?_,he,hm,h.circular,h.maximal⟩
  · rw [inner_as_set,Set.ncard_coe_finset,h.inner]
  rw [lines_as_set,Set.ncard_coe_finset,h.dirs]

end Directions
