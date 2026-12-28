module

public import Directions.Conic.DuoSharp

/-!
# Sharp concentration for the union using only cross directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P Q V : Finset ℂ} {n D : ℕ}

/-- Equal sizes are required, but no disjointness or prohibition on lines. -/
theorem direction_joint_conic (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*n) :
    ∃ A ⊆ P ∪ Q, (P ∪ Q).card ≤ A.card+(2*D-1) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) ∧
      ∀ U ⊆ P ∪ Q, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ U, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
        2*D+3 < U.card → U ⊆ A := by
  change {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
  rw [Third.card_cross] at hm
  obtain ⟨F,f,B,h⟩ := Duo.joint hd hn hp hq hm hs hv ht
  refine ⟨B.image F.symm,?_,?_,h.gen.image_affine F.symm,h.conic.image_affine F.symm,?_⟩
  · have := image_mono F.symm h.sub
    rwa [image_affine_symm] at this
  · have := h.bound
    rw [card_image_of_injective _ F.injective] at this
    rw [card_image_of_injective _ F.symm.injective]
    omega
  intro U hu hU hc
  have := image_mono F.symm (h.dominates (image_mono F hu) (OnConic.image_affine hU F)
    (by rwa [card_image_of_injective _ F.injective]))
  rwa [image_affine_symm] at this

theorem direction_joint_equality (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*n)
    (he : ∀ A ⊆ P ∪ Q, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
        A.card+(2*D-1) ≤ (P ∪ Q).card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (E : Finset ℂ), E ⊆ (P ∪ Q).image F ∧ E.card = 2*D-1 ∧
      0 ∈ E ∧ (∀ x ∈ E, -x ∈ E) ∧
      ((∀ x ∈ (P ∪ Q).image F, x ∉ E ↔ ‖x‖ = 1) ∨
       (∀ x ∈ (P ∪ Q).image F, x ∉ E ↔ x.re*x.im = 1)) := by
  change {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
  rw [Third.card_cross] at hm
  obtain ⟨F,f,B,h⟩ := Duo.joint hd hn hp hq hm hs hv ht
  have hs' := image_mono F.symm h.sub
  rw [image_affine_symm] at hs'
  have hc := he _ hs' (h.conic.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective,←card_image_of_injective (P ∪ Q) F.injective] at hc
  have hl : B.card+2*(D-1)+1 ≤ ((P ∪ Q).image F).card := by omega
  obtain ⟨hz,hb,_⟩ := h.full hl
  refine ⟨F,(P ∪ Q).image F \ B,sdiff_subset,?_,hz,hb,?_⟩
  · rw [card_sdiff_of_subset h.sub]
    have := h.bound
    omega
  have hab (x) (hx : x ∈ (P ∪ Q).image F) : x ∉ (P ∪ Q).image F \ B ↔ f x := by
    simp only [mem_sdiff,hx,true_and,not_not]
    exact ⟨h.onCurve x,fun ht => by_contra fun hn => h.offCurve x (mem_sdiff.mpr ⟨hx,hn⟩) ht⟩
  rcases h.centered hl with rfl|rfl
  · exact Or.inl hab
  exact Or.inr hab


/-- The same number of exceptions is necessary even with disjoint colour
classes, one convex and each separately in general position. -/
theorem direction_joint_example (hd : 2 ≤ D) (hn : 2*D+4 ≤ n) :
    ∃ (P Q S : Finset ℂ) (m : ℕ), P.card = n ∧ Q.card = n ∧ Disjoint P Q ∧
      (∀ x ∈ P, x ∈ (convexHull ℝ (P : Set ℂ)).extremePoints ℝ) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      m+(D-1)^2 = D*n+(1-n%2) ∧ m ≤ D*n ∧
      (∀ x, x ∈ S ↔ x ∈ P ∪ Q ∧ ‖x‖ = 1) ∧ S.card+(2*D-1) = 2*n ∧
      ∀ U ⊆ P ∪ Q, S.card ≤ U.card → (∃ a b c d e f : ℝ,
        (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ U, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) → U = S := by
  obtain ⟨P,Q,S,m,h,he,hm⟩ := Duo.disjoint_example hd hn
  refine ⟨P,Q,S,m,h.size₁,h.size₂,h.disjoint,h.convex,h.general,?_,he,hm,h.circle,h.count,h.maximal⟩
  exact (Third.card_cross P Q).trans h.directions

end Directions
