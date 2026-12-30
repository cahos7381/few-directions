module

public import Directions.Conic.TenthTransfer
public import Addenda.Results.Regular
public import Lift30.Background.Orders.Shared
public import Addenda.Configurations.Step

/-!
# Stability and the second midpoint multiplicity at the ten-power threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Duo Third Trim LinearBound
local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

variable {P Q V O : Finset ℂ} {n D : ℕ}

theorem direction_regular_stability_tenth (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*P.card^7 ≤ V.card^10)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card)
    (he : ∀ B ⊆ P, (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ B, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) →
      B.card+2*(D-1) ≤ P.card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (A : Finset ℂ) (h : ℕ), 0 < h ∧ Even h ∧ A ⊆ P.image F ∧
      (∀ x ∈ P.image F, x ∈ A ↔ ‖x‖ = 1) ∧ (∀ x ∈ A, x^h = 1) ∧
      (lines A).card = h ∧ A.card+2*(D-1) ≤ P.card ∧ P.card ≤ A.card+2*(D-1)+1 ∧
      h-A.card + 7*(D-1) + D*P.card ≤ (lines P).card + 30*(D-1)^2 + 1 ∧
      (A.filter (fun x => -x ∉ A)).card ≤ 30*(D-1)-6 ∧
      (∀ r : ℕ, 0 < r → ∀ G : ℂ ≃ᵃ[ℝ] ℂ, (∀ x ∈ A, (G x)^r = 1) → h ≤ r) ∧
      (∀ B ⊆ P.image F, OnConic B → 2*D+3 < B.card → B ⊆ A) ∧
      Layered (P.image F) A D h := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.single hd hn hs hv (by
    rwa [lines_as_set,Set.ncard_coe_finset] at hm) ht
  exact direction_regular_stability hd hn hu hu' hu'' hm he

theorem direction_regular_gap_tenth (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (ht : 2*10^93*((D+1)/2)^14*P.card^7 ≤ V.card^10)
    (hm : (lines P).card + 30*(D-1)^2 + 1 < D*P.card + 7*(D-1)) :
    ∃ B ⊆ P, OnConic B ∧ P.card ≤ B.card + (2*D-3) := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.single hd hn hs hv (by nlinarith) ht
  exact direction_regular_gap hd hn hu hu' hu'' hm

theorem direction_joint_stability_tenth (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (A B : Finset ℂ) (h : ℕ) (v : ℂ),
      let X := P.image F
      let Y := Q.image F
      let k := D-1
      let m := (crossCodes P Q).card
      Near X Y A B n D C₀ ∧ Layers A B h 1 v ∧
      X.filter C₀ = A ∧ Y.filter C₀ = B ∧
      A ⊆ roots h ∧ B ⊆ layer h v ∧ (crossCodes A B).card = h ∧
      n ≤ h+2*k+1 ∧ h+(D*n-m) ≤ n+30*k^2+9*k ∧
      ((Even h ∧ B ⊆ roots h ∧ 2 ≤ (X ∩ Y).card ∧
        n+(D*n-m)+5*k ≤ (X ∩ Y).card+30*k^2+2) ∨
       (Odd h ∧ negs B ⊆ roots h ∧ X ∩ Y ⊆ {0} ∧
        n+7 ≤ (X ∩ negs Y).card+29*k ∧
        k*unmatched X Y+8*k+(D*n-m) ≤ 29*k^2+1) ∨
       (Even h ∧ v^h ≠ 1 ∧ 0 ∉ X ∪ Y ∧ Disjoint X Y ∧
        (A ∪ B).card+2*k = (X ∪ Y).card ∧
        SymmetricAtZero (X \ A) ∧ SymmetricAtZero (Y \ B))) := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.joint hd hn hp hq hs hv hm ht
  exact direction_joint_stability hd hn hp hq hu hu' hu'' hm he

theorem direction_joint_gap_tenth (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card) :
    (P ∩ Q).card ≤ 1 ∨ n ≤ (P ∩ Q).card+30*(D-1)^2 := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.joint hd hn hp hq hs hv (by
    change {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
    rwa [Third.card_cross] at hm) ht
  exact direction_joint_gap hd hn hp hq hu hu' hu'' hm he

theorem direction_joint_mirror_tenth (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+(2*D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    ∃ c ∈ P ∪ Q, P ∩ Q ⊆ {c} ∧
      n+7 ≤ (P ∩ Q.image (fun y => c+c-y)).card + 29*(D-1) := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.joint hd hn hp hq hs hv hm ht
  exact direction_joint_mirror hd hn hp hq hu hu' hu'' hm he hi

theorem direction_joint_half_turns_tenth (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    (Disjoint P Q ∧ ∀ c : ℂ, (P ∩ Q.image (fun y => c+c-y)).card ≤ 2*D) ∨
    (∃ c : ℂ, P ∩ Q ⊆ {c} ∧
      n ≤ (P ∩ Q.image (fun y => c+c-y)).card+7*(D-1)+2 ∧
      2*D+2 < (P ∩ Q.image (fun y => c+c-y)).card ∧
      ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ 2*D+2) := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.joint hd hn hp hq hs hv hm ht
  exact direction_joint_half_turns hd hn hp hq hu hu' hu'' hm he hi

theorem direction_joint_centre_tenth (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+(2*D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    ∃ c ∈ P ∪ Q, P ∩ Q ⊆ {c} ∧
      n+5 ≤ (P ∩ Q.image (fun y => c+c-y)).card + 7*(D-1) + 6/D ∧
      2*D+2 < (P ∩ Q.image (fun y => c+c-y)).card ∧
      ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ 2*D+2 := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.joint hd hn hp hq hs hv hm ht
  exact direction_joint_centre hd hn hp hq hu hu' hu'' hm he hi

theorem direction_joint_second_tenth (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) {c : ℂ}
    (hc : 2*D < (P ∩ Q.image (fun y => c+c-y)).card) :
    ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ D := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.joint hd hn hp hq hs hv hm ht
  exact direction_joint_second hd hn hp hq hu hu' hu'' hm he hi hc

theorem direction_joint_peak_tenth (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+(2*D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    ∃ c ∈ P ∪ Q, P ∩ Q ⊆ {c} ∧
      n+5 ≤ (P ∩ Q.image (fun y => c+c-y)).card + 7*(D-1) + 6/D ∧
      2*D+2 < (P ∩ Q.image (fun y => c+c-y)).card ∧
      ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ D := by
  obtain ⟨U,hu,hu',hu''⟩ := Views.Tenth.joint hd hn hp hq hs hv hm ht
  exact direction_joint_peak hd hn hp hq hu hu' hu'' hm he hi

end Directions
