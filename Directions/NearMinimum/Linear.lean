module

public import Directions.NearMinimum.LinearSharp

/-!
# Sharp conic concentration under a linear upper bound on directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P V : Finset ℂ} {n D : ℕ}

/-- The unique principal conic contains every conic subset with more than
2D+2 points. In particular its trace is the unique largest conic subset. -/
theorem linear_conic (hd : 2 ≤ D) (hg : General P) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (hn : 9000000*D^7 ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7) :
    ∃ U ⊆ P, OnConic U ∧ P.card ≤ U.card+2*(D-1) ∧
      ∀ B ⊆ P, OnConic B → 2*D+2 < B.card → B ⊆ U := by
  obtain ⟨A,hA,he,ha⟩ := LinearBound.conic hd hg hs hv hn hm ht
  obtain ⟨U,hu,hq,hs',h⟩ := LinearBound.dominant hg hA he ha
  exact ⟨U,hu,hq,ha.trans (Nat.add_le_add (card_le_card hs') (le_refl _)),
    fun _ hb hB hc => h _ hb hB (by omega)⟩

/-- Literal inverse theorem, with D allowed to grow with n. -/
theorem direction_conic_linear (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hg : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({x,y,z} : Set ℂ))
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card) :
    ∃ A ⊆ P, P.card ≤ A.card+2*(D-1) ∧ ∃ a b c d e f : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  obtain ⟨A,hA,hq,he,_⟩ := linear_conic hd hg hs hv hn hm ht
  exact ⟨A,hA,he,hq⟩

/-- Sharp for each n above the indicated threshold. All the exceptional
points may be interior, and the directions can be counted exactly. -/
theorem direction_conic_linear_sharp (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ n)
    (ht : 10^30*((D+1)/2)^9 ≤ n^2) :
    ∃ (P V : Finset ℂ) (m : ℕ), P.card = n ∧ V ⊆ P ∧ V.card+2*(D-1) = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) ∧
      7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7 ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = 2*(D-1) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      m+D^2 = D*n+1+D*(n%2) ∧ m ≤ D*n ∧ (∀ x ∈ V, ‖x‖ = 1) ∧
      ∀ A ⊆ P, V.card ≤ A.card → (∃ a b c d e f : ℝ,
        (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) → A = V := by
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 1 ≤ 7)
  rw [pow_one] at h₁
  obtain ⟨P,A,m,h,he,hm⟩ := LinearBound.model hd (by omega : 4*D+1 ≤ n)
  refine ⟨P,A,m,h.size,h.sub,h.hull,h.gen,h.vertex,
    LinearBound.sufficient hd hn ht h.hull.ge,?_,?_,he,hm,h.circular,h.maximal⟩
  · rw [inner_as_set,Set.ncard_coe_finset,h.inner]
  rw [lines_as_set,Set.ncard_coe_finset,h.dirs]

end Directions
