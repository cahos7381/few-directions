module

public import Directions.Arithmetic.Arithmetic28Examples
public import Directions.Arithmetic.CoronaNumbers

/-!
# The gap of four directions on a rational ellipse

The two missing diagonal products, if present, do not destroy every
four-term progression in the completed set. Odd cardinality then rules
out this branch, including the possible order-four period.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise

namespace Directions.Arithmetic

open Corona Turn Turn.Petals Turn.Critical Phase

variable {P : Finset ℂ} {F : PlaneMap} {A H X : Finset ℂˣ} {n m h k : ℕ}

theorem complete_period (hp : RationalFrame P) (hF : P.image F = coords A)
    (hu : UnitSet (coords A)) (ha : A.Nonempty) (hd : 3*(A*A).card < 4*(lines P).card) :
    (A*A).mulStabilizer.card ≤ 6 := by
  by_cases hh : 1 < (A*A).mulStabilizer.card
  · have hs : codes (P.image F) ⊆ (coords (A*A)).image (-·) := by
      rw [hF,codes_units hu]
      exact image_mono _ (coords_mono (restricted_subset _))
    have ht := hp.dense_period F hh (exact_neg (full_order (ha.mul ha))).periodic hs
      (by rw [card_image_of_injective _ neg_injective,card_coords];exact hd)
    rw [IntermediateField.finrank_bot] at ht
    exact (le_capacity (by decide : 0<1) ht).trans_eq capacity_one
  omega

theorem shell_even (s : Shell A H X) (hh : H.card ≤ 6) : Even A.card := by
  have hc := s.balance
  rw [s.toCompletion.size] at hc
  have hl := s.size_full
  have ht := s.gap_exact
  have h4 : H.card ≠ 4 := by
    intro he
    obtain ⟨d,hd,ho,hv⟩ := s.odd_factor (by omega)
    rw [he] at hv
    have := Nat.le_of_dvd (by decide : 0<4) hv
    rw [Nat.odd_iff] at ho
    have he' : d=3 := by omega
    subst d
    exact absurd hv (by decide)
  rw [Nat.even_iff]
  rcases (show H.card = 2 ∨ H.card = 6 by omega) with e|e <;> rw [e] at hc <;> omega

theorem ellipse_four (hp : RationalFrame P) (he : OnEllipse P)
    (hn : 6≤P.card) (hm : (lines P).card+4=2*P.card) :
    2∣P.card ∨ 6∣(P.card+1) := by
  obtain ⟨F,A,hF,hu,h₁⟩ := as_circle he (by omega)
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(restricted A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu]
  let H := (A*A).mulStabilizer
  rcases (missing A).eq_empty_or_nonempty with h|h
  · have hw : A*A=restricted A :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) (restricted_subset _)
    have hc : Completion A H (A*H) := ⟨⟨1,h₁⟩,rfl,rfl,by rw [hw];omega⟩
    have hH : H.card ≤ 6 := complete_period hp hF hu ⟨1,h₁⟩ (by rw [hw];omega)
    have hb := hc.balance
    have hd := card_le_card hc.contain
    rw [hw] at hb
    have h4 : 4 ≤ H.card := by omega
    rw [hc.size] at hb
    rcases (show H.card = 4 ∨ H.card = 5 ∨ H.card = 6 by omega) with hv|hv|hv <;>
      rw [hv] at hb <;> omega
  have s : Shell A H (A*H) := EdgeCase.shell ⟨hu,by omega,h⟩
  have hh : H.card ≤ 6 :=
    complete_period hp hF hu ⟨1,h₁⟩ (by have := s.size_full;omega)
  exact .inl (by rw [ha];exact even_iff_two_dvd.mp (shell_even s hh))

theorem minimum_le (h6 : m+5≤2*n → 6∣n ∧ m+6=2*n)
    (h4 : m+4=2*n → 2∣n ∨ 6∣(n+1)) : minimum n ≤ m := by
  unfold minimum saving
  by_cases hm : m+5≤2*n
  · obtain ⟨hn,he⟩ := h6 hm
    rw [ite_eq_left hn]
    omega
  by_cases he : m+4=2*n
  · rw [ite_eq_left (h4 he)]
    split <;> omega
  split_ifs <;> omega

theorem rational_ellipse_min (hp : RationalFrame P) (he : OnEllipse P) (hn : 3≤P.card) :
    minimum P.card ≤ (lines P).card := by
  by_cases hs : P.card<6
  · have := (rational_conic hp he.general he.onConic).not_six (by omega)
    have := Jet.lower he.general hn
    unfold minimum saving
    split_ifs <;> omega
  apply minimum_le _ (ellipse_four hp he (by omega))
  intro hm
  obtain ⟨hd,hc,_⟩ := hp.hexagons IntermediateField.finrank_bot he hm
  exact ⟨hd,hc⟩

end Directions.Arithmetic
