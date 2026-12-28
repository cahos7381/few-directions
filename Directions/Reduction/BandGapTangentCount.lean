module

public import Directions.Reduction.BandGapTangentPredict

/-!
# Unpredictability for directed pairs with boundedly many target tags
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {L Q : ℕ} {T : Finset ℝ}
variable {e f : ℂ × ℂ}

def SmallCells {α : Type} (P : Finset ℂ) (Q L : ℕ) (c : ℂ → α) :=
  ∀ u, 2*Q*(P.filter fun x => c x = u).card*L ≤ P.card

theorem sparse_decoding (hq : 0 < Q) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ 2*P.card → ¬ Chief P 2 →
      ∀ E ⊆ P.offDiag, ∀ c a T, SmallCells P Q L c → Decodes P E L T c a →
      Q*E.card ≤ Q*(P.card*(T.card*L)) + 8*P.card^2 := by
  obtain ⟨L,N,hL,hu⟩ := color_unpredictable Cell (show 2 ≤ 2 from le_rfl) hq
  refine ⟨L,N,hL,?_⟩
  intro P hp hn hm hchief E hE c a T hc hd
  obtain ⟨g,hg⟩ := choose_decoders hp hE hd
  have h₁ := (card_le_card hg).trans ((card_union_le _ _).trans
    (Nat.add_le_add (count_cut_pairs hp hL T) card_biUnion_le))
  refine (Nat.mul_le_mul_left Q h₁).trans ?_
  rw [Nat.mul_add, mul_sum]
  refine Nat.add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _u : Phase, 2 * P.card^2 :=
      sum_le_sum fun u _ => directed_count (hu P hp hn hm hchief c hc (g u))
    _ = 8 * P.card^2 := by
      rw [sum_const, nsmul_eq_mul, show (univ : Finset Phase).card = 4 by decide]
      ring

end BandGap

end Directions
