module

public import Addenda.Limits.PackLeast

/-!
# Explicit values and sharp quasiperiod for the six-point conic count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trace.Triple Trim Corners
open scoped Classical

variable {P A X : Finset ℂ} {h n d : ℕ} {u : ℂ}

/-- Exact correction table, including the three larger orders obtained by descent. -/
theorem direction_six_table :
    table 6 = 0 ∧ table 12 = 4 ∧ table 30 = 96 ∧ table 42 = 80 ∧
    table 60 = 100 ∧ table 84 = 100 ∧ table 210 = 368 ∧ table 420 = 580 :=
  Packing.checked

/-- A divisibility-only formula for every positive even size. -/
theorem direction_six_closed (hh : 0 < h) (he : Even h) :
    12*(Triple.value h : ℤ) =
      3*(h:ℤ)^2 - (if 4 ∣ h then 9*(h:ℤ) else 15*(h:ℤ)-18) +
        (if 3 ∣ h then 16*(h:ℤ) + 4*Packing.bonus h else 0) :=
  Packing.total hh he

/-- Among positive even steps the least one giving quadratic sequences on
all sufficiently large progressions is exactly 840. -/
theorem direction_six_least_period (hd : Even d) :
    (∃ n : ℕ, ∀ h, n ≤ h → Even h →
      Triple.value (h+3*d) + 3*Triple.value (h+d) =
      3*Triple.value (h+2*d) + Triple.value h) ↔ 840 ∣ d :=
  Packing.equivalence hd

/-- Reach the explicit arithmetic count without evaluating any complex roots. -/
theorem direction_six_exact (hn : 55002 ≤ P.card) (hg : General P)
    (hm : (lines P).card+5 ≤ 2*P.card) (hs : A ⊆ P) (hq : OnConic A)
    (hc : P.card = A.card+2) (he : ∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) :
    let h := P.card-2
    Even h ∧ (lines P).card+6 = 2*P.card ∧
    12*(count P 6 : ℤ) = Packing.twelve h ∧
    count P 5 + 6*count P 6 + h.choose 5 = P.card.choose 5 := by
  obtain ⟨hv,hl,hf,ht⟩ := direction_six_extremal hn hg hm hs hq hc he
  dsimp only
  rw [hf]
  exact ⟨hv,hl,Packing.total (by omega) hv,ht⟩

/-- No exclusions are charged twice, including in the order-six intersection. -/
theorem direction_six_small (hh : 0 < h) (he : Even h) (ha : 7 ≤ A.card)
    (hr : ∀ x ∈ A, x^h = 1) (hp : (code u)^h = 1)
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) (hg : General (insert (-u) (insert u A))) :
    let Z := Seven.zone A (code u)
    3*(remainder A u).card + 3*(remainder (Z 6) u).card =
      (seeds A (code u) first Seven.narrow).card + 3*(seeds A (code u) second Seven.narrow).card +
      3*(remainder (Z 60) u).card + 3*(remainder (Z 42) u).card := by
  have hs : A ⊆ roots h := fun x hx => (mem_roots hh).mpr (hr x hx)
  exact Seven.formula (O := figure A u) (h := h)
    ⟨figure_pair (fun _ hx => roots_unit hh (hs hx)) hg hn ho,ha,hh,he,hs,(mem_roots hh).mpr hp⟩

end Directions
