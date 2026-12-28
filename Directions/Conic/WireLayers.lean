module

public import Directions.Conic.WireMarked

/-!
# Summing the marked incidences and the heavy conic tail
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

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L : ℕ}

theorem split_lit (P : Finset ℂ) (R : ℕ) :
    litSquare P R ≤ 4*R^2*(litFamily P R).card + litSquare P (2*R) := by
  have hh (X) (_ : X∈litFamily P R) :
      (lamps P X).card^2≤4*R^2+if 2*R≤(lamps P X).card then (lamps P X).card^2 else 0 := by
    split
    · exact Nat.le_add_left ..
    next he => have := Nat.pow_le_pow_left (le_of_not_ge he) 2;nlinarith
  apply (sum_le_sum hh).trans_eq
  have he : (litFamily P R).filter (fun X => 2*R≤(lamps P X).card) = litFamily P (2*R) := by
    ext X
    simp only [mem_filter,family_lit]
    exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩,fun ⟨h,h'⟩ => ⟨⟨h,by omega⟩,h'⟩⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,←sum_filter,he,litSquare]

theorem lit_le_pairs (P : Finset ℂ) (R : ℕ) : litSquare P R≤pairs P R := by
  have hs : litFamily P R ⊆ family P R := by
    intro X hx
    obtain ⟨h,h'⟩ := family_lit.mp hx
    exact in_family.mpr ⟨h,h'.trans (card_filter_le ..)⟩
  exact le_trans (sum_le_sum (fun X _ => Nat.pow_le_pow_left
    (show (lamps P X).card≤X.card from card_filter_le ..) 2)) (sum_le_sum_of_subset hs)

theorem lit_upper (hP : Regular P) (hm : modest P) (hr : 0<R) :
    4*R*litSquare P R ≤ 3*R*P.card^2 + 4064000000*P.card^2 := by
  suffices ∀ i R : ℕ, P.card+1≤R+i → 0<R →
      4*R*litSquare P R ≤ 3*R*P.card^2 + 4064000000*P.card^2 from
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
    · have he : 4*litSquare P R≤3*P.card^2 :=
        (Nat.mul_le_mul_left _ (lit_le_pairs P R)).trans (large_squares hP.gen ha hm)
      linarith only [Nat.mul_le_mul_left R he,Nat.zero_le (P.card^2)]
    have hh := ih (2*R) (by omega) (by omega)
    have hb := marked_incidence hP hr (by omega)
    have hc := Nat.mul_le_mul_left (8*R) (split_lit P R)
    linarith only [hh,hb,hc]

end Wiring

end Directions
