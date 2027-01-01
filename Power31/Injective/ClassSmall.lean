/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ClassSquare

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

private theorem square_aux {A R S N D W M : ℕ}
    (hR : 0 < R) (hA : A ≤ S*n)
    (hM : R*M ≤ R*(R*W) + 9*R*N*A + 1152*A^2)
    (hN : 27*D*S^2*N ≤ A)
    (hK : 3456*D*S^2 ≤ R)
    (hW : 3*D*R*W ≤ n^2) : D*M ≤ n^2 := by
  have hs := Nat.mul_le_mul hN hA
  have hr := Nat.mul_le_mul_left (3456*D) (Nat.pow_le_pow_left hA 2)
  have hu : 27*D*N*A ≤ n^2 := by
    by_cases h : S=0
    · simp [h] at hA
      simp [hA]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S^2 by positivity)
    linarith only [hs,Nat.mul_le_mul_right (S*n) hA]
  apply Nat.le_of_mul_le_mul_left _ hR
  linarith only [Nat.mul_le_mul_left (3*D) hM,hr,Nat.mul_le_mul_right (n^2) hK,
    Nat.mul_le_mul_left R hu,Nat.mul_le_mul_left R hW]

theorem small_moment (hx : Drawn x) (A D : ℕ) (ha : 0 < A) :
    ∃ q : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset (people x L),
      (∀ p ∈ P, p.val ∈ Tail.axis (A*n)) → ∀ J : Finset ℤ,
      q*mass P J ≤ n^2 → D*moment P J ≤ n^2 := by
  let S := 3*A
  let R := 3456*D*S^2+1
  have hr : 0 < R := Nat.succ_pos _
  have hmul : StrictMono fun n : ℕ => A*n := fun _ _ hlt => Nat.mul_lt_mul_of_pos_left hlt ha
  refine ⟨3*D*R,?_⟩
  filter_upwards [hmul.tendsto_atTop.eventually (hx.plots (27*D*S^2) 0),
    eventually_gt_atTop 0] with n hn h₀ P hP J hJ
  obtain ⟨Q,F,N,hQ,hf,hN,hl,_⟩ := hn
  have hb : 2*(A*n)+1 ≤ S*n := by unfold S; nlinarith
  exact square_aux hr hb (square_bound hx hQ hf hP hN hr J) hl.le (Nat.le_succ _) hJ

theorem few_pairs (hx : Drawn x) (A D : ℕ) (ha : 0 < A) :
    ∃ q : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset (people x L),
      (∀ p ∈ P, p.val ∈ Tail.axis (A*n)) → ∀ J : Finset ℤ,
      q*J.card ≤ n → D*moment P J ≤ n^2 := by
  obtain ⟨q,hq⟩ := small_moment (L:=L) hx A D ha
  refine ⟨q*(3*A),?_⟩
  filter_upwards [hq,eventually_gt_atTop 0] with n hn h₀ P hP J hJ
  apply hn P hP J
  have hb : 2*(A*n)+1 ≤ 3*A*n := by nlinarith
  have ht : mass P J ≤ J.card * (3*A*n) :=
    (weight_bound hx hP).trans (Nat.mul_le_mul_left _ hb)
  linarith only [Nat.mul_le_mul_left q ht,Nat.mul_le_mul_right n hJ]

theorem pairs_le {X Y : Finset (people x L)} (hX : X ⊆ P) (hY : Y ⊆ P)
    (he : ∀ i ∈ X, ∀ k ∈ Y, ∃ a, a.val ∈ J ∧ joins x L i k a) :
    X.card * Y.card ≤ moment P J := by
  have hs : X ×ˢ Y ⊆ (classes P J).biUnion (fun C => C.2 ×ˢ C.2) := by
    rintro ⟨i,k⟩ h
    obtain ⟨hi,hk⟩ := mem_product.mp h
    obtain ⟨a,ha,he⟩ := he i hi k hk
    obtain ⟨C,hc,_,hi',hk'⟩ := occurs (hX hi) (hY hk) ha he
    exact mem_biUnion.mpr ⟨C,hc,mem_product.mpr ⟨hi',hk'⟩⟩
  simpa only [card_product,←sq,moment] using (card_le_card hs).trans card_biUnion_le

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
