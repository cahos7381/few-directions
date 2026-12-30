/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryExamples
public import Lift30.Incidence.ArbitraryPole

/-!
# Optimal integer gaps from the parity of the core and the axial line bound
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

namespace Wheel

variable {P A : Finset ℂ} {h B n a t m : ℕ} {p : ℂ}

theorem threshold_low (B n : ℕ) : 17 ≤ threshold B n := by
  unfold threshold
  split_ifs <;> omega

theorem threshold_high (B n : ℕ) : threshold B n ≤ 19+2*(n%2) := by
  unfold threshold
  split_ifs <;> omega

theorem saving (ne : a+2 ≤ n) (nf : n ≤ a+3) (ah : a ≤ h) (at' : a ≤ t)
    (he : Even h) (te : a+3 ≤ n → Even t) (head : h+t ≤ m+14)
    (bonus : h+t ≤ m+12 ∨ n+2 ≤ B+h) :
    2*n < m + threshold B n := by
  simp only [Nat.even_iff] at he te
  unfold threshold
  split_ifs <;> omega

theorem Shape.price (v : Shape P A h p) (e : Ceiling) (hb : LineBound P B) :
    2*P.card < (codes P).card + threshold B P.card := by
  have hs := v.regular.size v.pos
  have hf := v.main.bound
  have hu := e.all_bound v.pos v.nz v.off
  have hc := Shape.cover P A p
  by_cases he : A.card + 2 ≤ P.card
  · have hh := v.even he
    have ht := v.target_sub hh
    have hl := base_count v.pos v.regular v.main.sub v.off ht v.target_seen
    refine saving he (by omega) hs (card_le_card hc) hh v.target_even (by omega) ?_
    by_cases hd : ∃ x ∈ roots h, x^2 = code p
    · obtain ⟨x,hx,hx'⟩ := hd
      exact Or.inr (v.axis_holes hb hh hx hx')
    exact Or.inl (e.count_away v.pos hh v.regular v.main.sub v.nz v.off ht
      v.target_seen (v.axis_mem he) hd)
  have hh := base_count v.pos v.regular v.main.sub v.off v.regular.sub
    ((image_mono _ hc).trans v.target_seen)
  have := threshold_low B P.card
  omega

end Wheel

end Directions.BandGap.Lift

