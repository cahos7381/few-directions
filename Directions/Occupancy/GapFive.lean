module

public import Directions.Occupancy.SignTransfer

/-!
# Exact spectrum through 2n−5

The transfer to a finite group and the two-colour argument require
only 146 outer points. The larger general threshold comes from finding
an ellipse, prior to the use of additive combinatorics on the circle.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {A : Finset ℂˣ} {B : Finset ℂ}

theorem complete_five (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hu : UnitSet (coords A)) (hn : 146 ≤ A.card)
    (hm : width A + 3 ≤ 2*A.card) : A*A = restricted A := by
  rw [← total_card hu] at hm
  exact circle_complete ha h1 hu hn hm

theorem inverse_five (h1 : 1 ∈ B) (ha : AntipodeFree B) (hu : UnitSet B)
    (hn : 146 ≤ B.card) (hm : (codes (insert 0 B)).card + 3 ≤ 2*B.card) :
    ∃ (S : Finset ℂ) (q h : ℕ), Fits B S q h ∧ (codes (insert 0 B)).card = (2*q-1)*h := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [card_coords] at hn hm
  have h1' : 1 ∈ A := mem_coords.mp h1
  exact inverse_units_full h1' ha hm (signed_full hu (complete_five ha h1' hu hn hm))

end Phase

variable {n m : ℕ} {P : Finset ℂ} {p : ℂ}

theorem centred_cyclic_five (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : 147 ≤ P.card) (hm : (lines P).card + 5 ≤ 2*P.card) :
    ∃ q h, InPattern P p q h ∧ (lines P).card = (2*q-1)*h := by
  obtain ⟨F,B,hf,heq,hc,h1,hu⟩ := he.normal hp (by omega)
  have hg' := hg.image_affine F
  rw [heq] at hg'
  have hl := card_codes_affine F P
  rw [heq, ← card_lines P] at hl
  obtain ⟨S,q,h,hs,hd⟩ := Phase.inverse_five h1 (hg'.antipodeFree hu) hu (by omega) (by omega)
  exact ⟨q,h,⟨F,B,S,hf,heq,hs⟩,hl.symm.trans hd⟩

theorem centred_five_iff (hn : 147 ≤ P.card) (hm : m+5 ≤ 2*P.card) :
    (General P ∧ p ∈ P ∧ CentredEllipse P p ∧ (lines P).card = m) ↔
    ∃ q h, InPattern P p q h ∧ m = (2*q-1)*h := by
  constructor
  · rintro ⟨hg,hp,he,rfl⟩
    exact centred_cyclic_five hg hp he hn hm
  · rintro ⟨q,h,hs,rfl⟩
    obtain ⟨hg,hi,hl⟩ := hs.valid
    exact ⟨hg,hi.1,hs.ellipse,hl⟩

def fiveThreshold : ℕ := 60000

theorem five_explicit : fiveThreshold ≤ 60000 :=
  le_rfl

theorem cyclic_five_iff (hn : fiveThreshold ≤ P.card) (hm : m+5 ≤ 2*P.card) :
    (General P ∧ SingleInterior P p ∧ (lines P).card = m) ↔
    ∃ q h, InPattern P p q h ∧ m = (2*q-1)*h := by
  have hn₁ : 60000 ≤ P.card := hn
  constructor
  · rintro ⟨hg,hi,rfl⟩
    exact centred_cyclic_five hg hi.1 (single_five hn₁ hg hi hm) (by omega) hm
  · rintro ⟨q,h,hs,rfl⟩
    exact hs.valid

/-- Arithmetic classification in the same range. -/
theorem spectrum_five_iff (hn : fiveThreshold ≤ n) (hm : m+5 ≤ 2*n) :
    m ∈ spectrum n ↔ ∃ q h, Feasible n m q h := by
  constructor
  · rintro ⟨P,p,rfl,hg,hi,hl⟩
    obtain ⟨q,h,hs,hd⟩ := (cyclic_five_iff hn hm).mp ⟨hg,hi,hl⟩
    obtain ⟨he,hq,ho,hc⟩ := hs.parameters
    exact ⟨q,h,he,hq,ho,hc,hd⟩
  · rintro ⟨q,h,hs⟩
    exact hs.mem (by omega)

theorem spectrum_prime_five (hn : fiveThreshold ≤ n) (hm : m+5 ≤ 2*n) :
    m ∈ spectrum n ↔ Odd m ∧
      ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 :=
  (spectrum_five_iff hn hm).trans feasible_prime_iff

/-- Direct statement over the real affine plane. -/
theorem direction_spectrum_five {n m : ℕ} (hn : 60000 ≤ n) (hm : m+5 ≤ 2*n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 := by
  have he := spectrum_prime_five (five_explicit.trans hn) hm
  rw [← literal_spectrum] at he
  exact he

end Directions
