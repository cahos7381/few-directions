module

public import Directions.Conic.ThirdCover

/-!
# Conic extraction and the six-point problem at the two-thirds scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Third

variable {P V O : Finset ℂ} {m D q : ℕ}

/-- Only cross directions count. The two sets may meet. The second set
need not be in general position. -/
theorem direction_cross_conic (hv : ∀ x ∈ V,
      x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) (hl : 200 ≤ V.card)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ m)
    (ht : 2000*m^3 ≤ V.card^3*O.card) :
    ∃ A ⊆ O, V.card^2*O.card^2 ≤ 1000*m^3*A.card ∧ ∃ a b c d e f : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  change {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧ L = ray (x-y)}.ncard ≤ m at hm
  rw [card_cross] at hm
  obtain ⟨A,hs,hq,ha⟩ := observer hv hl hm ht
  exact ⟨A,hs,ha,hq⟩

theorem direction_cross_cover (hv : ∀ x ∈ V,
      x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) (hl : 200 ≤ V.card)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ m)
    (hq : 0 < q) (hq' : q ≤ O.card) (ht : 2000*m^3 ≤ V.card^3*q) :
    ∃ F : Finset (Finset ℂ), (∀ A ∈ F, A ⊆ O ∧ V.card^2*q^2 ≤ 1000*m^3*A.card ∧
      ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
        ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0) ∧
      (F : Set (Finset ℂ)).PairwiseDisjoint id ∧ (O \ F.biUnion id).card < q ∧
      V.card^2*q*F.card ≤ 1000*m^3+V.card^2*q := by
  change {L : Submodule ℝ ℂ | ∃ x ∈ V, ∃ y ∈ O, x ≠ y ∧ L = ray (x-y)}.ncard ≤ m at hm
  rw [card_cross] at hm
  obtain ⟨F,hF,hd,hb,h⟩ := extract hv hl hq ht hm hq'
  refine ⟨F,fun _ ha => ⟨(hF _ ha).1,(hF _ ha).2.2,(hF _ ha).2.1⟩,hd,hb,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (hq.trans_le hq')
  linarith only [h,Nat.zero_le (m^3*q)]

/-- When m ≤ Dn the scale v³ ≥ 2000 D³ n² suffices to force a conic of
size at least v² / (1000 D³ n), even allowing collinear triples. -/
theorem direction_conic_third (hd : 0 < D) (hn : 0 < P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*P.card)
    (ht : 2000*D^3*P.card^2 ≤ V.card^3) :
    ∃ A ⊆ P, V.card^2 ≤ 1000*D^3*P.card*A.card ∧ ∃ a b c d e f : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  have hl := linear_size hd hn (card_le_card hs) ht
  obtain ⟨A,hA,hq,ha⟩ := observer hv hl ((cross_le hs (Subset.refl _)).trans hm)
    (by linarith only [Nat.mul_le_mul_right P.card ht])
  refine ⟨A,hA,?_,hq⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < P.card^2)
  linarith only [ha]

/-- Six co-conic points, with no assumption of general position. -/
theorem direction_six_conic (hs : V ⊆ P) (hl : 200 ≤ V.card)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ m)
    (ht : 3500*m^3 < V.card^3*P.card) :
    ∃ A ⊆ P, A.card = 6 ∧ ∃ a b c d e f : ℝ,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ z ∈ A, a*z.re^2 + b*z.re*z.im + c*z.im^2 + d*z.re + e*z.im + f = 0 := by
  rw [lines_as_set,Set.ncard_coe_finset] at hm
  obtain ⟨B,hB,hq,h⟩ := maximum P
  have hb : 6 ≤ B.card := by
    by_contra! hn
    have he := sparse hs hv hl (b := 5) (fun A ha he => (h A ha he).trans (by omega))
    linarith only [he,ht,Nat.pow_le_pow_left hm 3]
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hb
  obtain ⟨a,b,c,d,e,f,hh,hz⟩ := hq
  exact ⟨A,ha.trans hB,hc,a,b,c,d,e,f,hh,fun _ hx => hz _ (ha hx)⟩

end Directions
