module

public import Directions.NearMinimum.HullSeven
public import Directions.NearMinimum.CountAll
public import Directions.Occupancy.ExtremalCounts

/-!
# Quantitative low spectrum and class counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {P : Finset ℂ} {p : ℂ} {n m : ℕ}

def Centres (n m : ℕ) := ∀ (P : Finset ℂ) (p : ℂ), P.card = n → General P →
  SingleInterior P p → (lines P).card = m → CentredEllipse P p

def Range (n m : ℕ) :=
  (2500 ≤ n ∧ 2*m ≤ 3*n+6) ∨ (16000 ≤ n ∧ 4*m ≤ 7*n)

theorem Range.centres (h : Range n m) : Centres n m := by
  rintro P p rfl hg hi rfl
  rcases h with h|h
  · exact centre hg hi h.1 h.2
  exact centre_seven hg hi h.1 h.2

theorem Centres.cyclic (h : Centres n m) (hn : 147 ≤ n) (hm : m+5 ≤ 2*n) :
    m ∈ spectrum n ↔ Odd m ∧
      ∃ q, Nat.Prime q ∧ q%4 = 3 ∧ q ∣ m ∧ 2*n ≤ m + m/q + 2 := by
  rw [←feasible_prime_iff]
  constructor
  · rintro ⟨P,p,rfl,hg,hi,rfl⟩
    obtain ⟨q,k,hs,hd⟩ := centred_cyclic_five hg hi.1 (h P p rfl hg hi rfl) hn hm
    obtain ⟨he,hq,ho,hc⟩ := hs.parameters
    exact ⟨q,k,he,hq,ho,hc,hd⟩
  rintro ⟨q,k,hs⟩
  exact hs.mem (by omega)

theorem Centres.count (h : Centres n m) (hn : 147 ≤ n) (hm : m+5 ≤ 2*n) :
    (shapes n m).Finite ∧ (shapes n m).ncard = lowCount n m := by
  have he : shapes n m = onEllipse n m := by
    ext C
    constructor
    · rintro ⟨P,p,rfl,hg,hi,rfl,rfl⟩
      exact ⟨P,p,rfl,hg,hi,h P p rfl hg hi rfl,rfl,rfl⟩
    rintro ⟨P,p,rfl,hg,hi,_,rfl,rfl⟩
    exact ⟨P,p,rfl,hg,hi,rfl,rfl⟩
  rw [he]
  exact count_centred_low (Or.inl hn) hm

theorem spectrum_range (h : Range n m) :
    m ∈ spectrum n ↔ Odd m ∧
      ∃ q, Nat.Prime q ∧ q%4 = 3 ∧ q ∣ m ∧ 2*n ≤ m + m/q + 2 := by
  apply h.centres.cyclic <;> unfold Range at h <;> omega

theorem class_range (h : Range n m) :
    (shapes n m).Finite ∧ (shapes n m).ncard = lowCount n m := by
  apply h.centres.count <;> unfold Range at h <;> omega

theorem strict (hg : General P) (hi : SingleInterior P p) (h : Range P.card (lines P).card)
    (hm : 4 * (lines P).card < 7 * (P.card-1)) : ∃ k, InModel P p k :=
  centred_strict hg hi.1 (h.centres P p rfl hg hi rfl) (by unfold Range at h;omega) hm

theorem closed (hg : General P) (hi : SingleInterior P p) (hn : 16000 ≤ P.card)
    (hm : 4 * (lines P).card ≤ 7 * (P.card-1)) :
    (∃ k, InModel P p k) ∨ (∃ k, InFour P p k) :=
  centred_seven_quarters hg hi.1 (centre_seven hg hi hn (by omega)) (by omega) hm

theorem lower (hn : 2500 ≤ P.card) (hg : General P) (hi : SingleInterior P p) :
    3*orderFor P.card ≤ (lines P).card := by
  unfold orderFor
  by_contra! h
  have := centred_minimum_bound hg hi.1 (centre hg hi hn (by omega)) (by omega)
  omega

theorem minimum (hn : 2500 ≤ n) : IsLeast (spectrum n) (6 * (n / 4) + 3) := by
  constructor
  · obtain ⟨P, hc, hg, hi, hd, _⟩ := upper_all (show 6 ≤ n by omega)
    exact ⟨P, 0, hc, hg, hi, by unfold orderFor at hd; omega⟩
  · rintro m ⟨P, p, rfl, hg, hi, rfl⟩
    have := lower hn hg hi
    unfold orderFor at this
    omega

theorem equality (hn : 2500 ≤ P.card) (hg : General P) (hi : SingleInterior P p) :
    (lines P).card = 6 * (P.card / 4) + 3 ↔
    ∃ F : PlaneMap, F p = 0 ∧ P.image F ⊆ model (orderFor P.card) := by
  have := orderFor_bounds P.card
  rw [show 6 * (P.card / 4) + 3 = 3 * orderFor P.card by unfold orderFor;omega]
  constructor
  · intro he
    obtain ⟨h,hs⟩ := strict hg hi (Or.inl ⟨hn,by omega⟩) (by omega)
    have ht : h = orderFor P.card := by have := hs.directions;omega
    exact ht ▸ hs.embedding
  · rintro ⟨F, _, hs⟩
    apply le_antisymm _ (lower hn hg hi)
    have hl := card_le_card (codes_mono hs)
    rw [card_codes_affine, ← card_lines, ← card_lines,
      card_lines_model (by omega) (orderFor_odd _)] at hl
    exact hl

end Corners

end Directions
