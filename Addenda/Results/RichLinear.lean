module

public import Directions.NearMinimum.RichProfile
public import Addenda.Results.RichTransfer
public import Directions.NearMinimum.Linear
public import Directions.Conic.Arbitrary
public import Directions.Conic.Joint

/-!
# Conditional inverse theorems for one or two sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Rich

variable {ℓ b₀ : ℕ} (hsz : SZ ℓ b₀) (hℓ : 0<ℓ) (hb₀ : 0<b₀)
include hsz hℓ hb₀

variable {P Q V O : Finset ℂ} {n D : ℕ}

/-- A conic common to two sets, using only directions from V to O. -/
theorem direction_cross_majority_sz (hd : 0 < D) (hn : 0 < O.card) (hs : V.card ≤ O.card)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : Views.Rich.size ℓ b₀ D O.card V.card)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ 2*D*O.card) :
    ∃ A ⊆ O, ∃ W ⊆ V, 2*O.card ≤ 3*A.card ∧ V.card ≤ 4*W.card ∧
      (∀ x ∈ A ∪ W, ∀ y ∈ A ∪ W, ∀ z ∈ A ∪ W, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A ∪ W, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  change {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
  rw [Third.card_cross] at hm
  obtain ⟨A,hA,W,hW,hg,hq,hw,ha⟩ := (hsz.input hℓ hb₀).cross hd hn hm hs hv (SZ.wide hℓ ht)
  exact ⟨A,hA,W,hW,ha,hw,hg,hq⟩

theorem linear_conic_sz (hd : 2 ≤ D) (hg : General P) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (hn : 9000000*D^7 ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (ht : Views.Rich.size ℓ b₀ ((D+1)/2) P.card V.card) :
    ∃ U ⊆ P, OnConic U ∧ P.card ≤ U.card+2*(D-1) ∧
      ∀ B ⊆ P, OnConic B → 2*D+2 < B.card → B ⊆ U := by
  obtain ⟨U,hu,hu',hu''⟩ := (hsz.input hℓ hb₀).single hd hn hs hv hm (SZ.wide hℓ ht)
  exact linear_conic hd hg hu hu' hn hm hu''

theorem direction_conic_linear_sz (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hg : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({x,y,z} : Set ℂ))
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : Views.Rich.size ℓ b₀ ((D+1)/2) P.card V.card)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card) :
    ∃ A ⊆ P, P.card ≤ A.card+2*(D-1) ∧ ∃ a b c d e f : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  obtain ⟨U,hu,hu',hu''⟩ := (hsz.input hℓ hb₀).single hd hn hs hv (by
    rwa [lines_as_set,Set.ncard_coe_finset] at hm) (SZ.wide hℓ ht)
  exact direction_conic_linear hd hn hu hg hu' hu'' hm

theorem direction_conic_arbitrary_sz (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : Views.Rich.size ℓ b₀ ((D+1)/2) P.card V.card)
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
  obtain ⟨U,hu,hu',hu''⟩ := (hsz.input hℓ hb₀).single hd hn hs hv (by
    rwa [lines_as_set,Set.ncard_coe_finset] at hm) (SZ.wide hℓ ht)
  exact direction_conic_arbitrary hd hn hu hu' hu'' hm

theorem direction_conic_arbitrary_equality_sz (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : Views.Rich.size ℓ b₀ ((D+1)/2) P.card V.card)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card)
    (he : ∀ A ⊆ P, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
        A.card+(2*D-1) ≤ P.card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (E : Finset ℂ), E ⊆ P.image F ∧ E.card = 2*D-1 ∧
      0 ∈ E ∧ (∀ x ∈ E, -x ∈ E) ∧
      ((∀ x ∈ P.image F, x ∉ E ↔ ‖x‖ = 1) ∨
       (∀ x ∈ P.image F, x ∉ E ↔ x.re*x.im = 1)) := by
  obtain ⟨U,hu,hu',hu''⟩ := (hsz.input hℓ hb₀).single hd hn hs hv (by
    rwa [lines_as_set,Set.ncard_coe_finset] at hm) (SZ.wide hℓ ht)
  exact direction_conic_arbitrary_equality hd hn hu hu' hu'' hm he

theorem direction_joint_conic_sz (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : Views.Rich.size ℓ b₀ ((D+1)/2) n V.card)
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
  obtain ⟨U,hu,hu',hu''⟩ := (hsz.input hℓ hb₀).joint hd hn hp hq hs hv (by
    change {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
    rwa [Third.card_cross] at hm) (SZ.wide hℓ ht)
  exact direction_joint_conic hd hn hp hq hu hu' hu'' hm

theorem direction_joint_equality_sz (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : Views.Rich.size ℓ b₀ ((D+1)/2) n V.card)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*n)
    (he : ∀ A ⊆ P ∪ Q, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
        A.card+(2*D-1) ≤ (P ∪ Q).card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (E : Finset ℂ), E ⊆ (P ∪ Q).image F ∧ E.card = 2*D-1 ∧
      0 ∈ E ∧ (∀ x ∈ E, -x ∈ E) ∧
      ((∀ x ∈ (P ∪ Q).image F, x ∉ E ↔ ‖x‖ = 1) ∨
       (∀ x ∈ (P ∪ Q).image F, x ∉ E ↔ x.re*x.im = 1)) := by
  obtain ⟨U,hu,hu',hu''⟩ := (hsz.input hℓ hb₀).joint hd hn hp hq hs hv (by
    change {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
    rwa [Third.card_cross] at hm) (SZ.wide hℓ ht)
  exact direction_joint_equality hd hn hp hq hu hu' hu'' hm he

end Directions
