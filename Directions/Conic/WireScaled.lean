module

public import Directions.Conic.WireQuiet

/-!
# An adjustable upper bound in terms of the largest trace
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

theorem scaled_large (hg : General P) (ht : 36*P.card≤r^2)
    (hm : ∀ X, Full P X → 3*D*X.card≤2*P.card) :
    4*D*pairs P r≤3*P.card^2 := by
  have hh (X) (hx : X∈family P r) : 3*D*X.card^2≤2*P.card*X.card := by
    rw [sq,←mul_assoc]
    exact Nat.mul_le_mul_right _ (hm X (in_family.mp hx).1)
  have hs := sum_le_sum hh
  rw [←mul_sum,←mul_sum,←totalHits] at hs
  have ht' := Nat.mul_le_mul_left P.card (large_incidence hg ht)
  unfold pairs
  linarith only [ht',hs]

theorem scaled_upper (hP : Regular P) (hm : ∀ X, Full P X → 3*D*X.card≤2*P.card) (hr : 0<R) :
    4*R*D*litSquare P R ≤ 3*R*P.card^2 + 4064000000*D*P.card^2 := by
  suffices ∀ i R : ℕ, P.card+1≤R+i → 0<R →
      4*R*D*litSquare P R ≤ 3*R*P.card^2 + 4064000000*D*P.card^2 from
    this (P.card+1) R (by omega) hr
  intro i
  induction i with
  | zero =>
    intro R ht _
    have he : litFamily P R=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hf,hh⟩ := family_lit.mp hx
      have := hh.trans ((show (lamps P X).card≤X.card from card_filter_le ..).trans
        (card_le_card hf.sub))
      omega
    simp [litSquare,he]
  | succ i ih =>
    intro R hR hr
    by_cases ha : 36*P.card≤R^2
    · have he : 4*D*litSquare P R≤3*P.card^2 :=
        (Nat.mul_le_mul_left _ (lit_le_pairs P R)).trans (scaled_large hP.gen ha hm)
      linarith only [Nat.mul_le_mul_left R he,Nat.zero_le (D*P.card^2)]
    have hh := ih (2*R) (by omega) (by omega)
    have hb := marked_incidence hP hr (by omega)
    have hc := Nat.mul_le_mul_left (8*R*D) (split_lit P R)
    linarith only [hh,Nat.mul_le_mul_left D hb,hc]

end Local

end Wiring

end Directions
