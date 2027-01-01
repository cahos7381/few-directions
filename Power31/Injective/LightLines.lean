/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichRare

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rich.Witness

variable {ι α : Type*} {L : Finset ι} {X Y : Finset α} {A B : ι → Finset α}
variable {s n m K H : ℕ}

/-- Ordered pairs on distinct lines do not overlap. -/
def Separated (L : Finset ι) (A : ι → Finset α) :=
  (L : Set ι).PairwiseDisjoint (fun l => (A l).offDiag)

theorem separated_of {L : Finset ι} {A : ι → Finset α}
    (h : ∀ l ∈ L, ∀ j ∈ L, ∀ x ∈ A l, ∀ y ∈ A l, x ≠ y → x ∈ A j → y ∈ A j → l=j) :
    Separated L A := by
  intro l hl j hj ne
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ h₁ h₂
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h₁
  obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
  exact ne (h l hl j hj x hx y hy hxy hx' hy')

theorem Separated.pairs (h : Separated L A) (hs : ∀ l ∈ L, A l ⊆ X) :
    ∑ l ∈ L, (A l).offDiag.card ≤ X.card^2 := by
  rw [←card_biUnion h,sq,←card_product]
  refine card_le_card ?_
  intro e he
  obtain ⟨l,hl,he⟩ := mem_biUnion.mp he
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp he
  exact mem_product.mpr ⟨hs _ hl h₁,hs _ hl h₂⟩

theorem mass_eq (A : ι → Finset α) (L : Finset ι) :
    ∑ l ∈ L, (A l).card^2 = (∑ l ∈ L, (A l).card) + ∑ l ∈ L, (A l).offDiag.card := by
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro l hl
  have h := Nat.le_mul_self (A l).card
  rw [offDiag_card,sq]
  omega

/-- Participants on all incidences of nontrivial lines. -/
def weight (L : Finset ι) (B : ι → Finset α) := ∑ l ∈ L, (B l).card

/-- The incidence count with multiplicities. -/
def rays (L : Finset ι) (A B : ι → Finset α) :=
  ∑ l ∈ L, (A l).card * (B l).card

theorem excess (L : Finset ι) (A B : ι → Finset α) :
    (rays L A B - weight L A)^2 ≤
      (∑ l ∈ L, (A l).card^2) * ∑ l ∈ L, (B l).offDiag.card := by
  let b : ι → ℕ := fun l => (B l).card - 1
  have h₁ : ∑ l ∈ L, (b l)^2 ≤ ∑ l ∈ L, (B l).offDiag.card := by
    refine sum_le_sum ?_
    intro l _
    dsimp [b]
    rw [offDiag_card,sq]
    rcases (B l).card with _ | c
    · simp
    simp only [Nat.add_sub_cancel]
    exact Nat.le_sub_of_add_le (by nlinarith)
  have h₂ : rays L A B ≤ weight L A + ∑ l ∈ L, (A l).card * b l := by
    rw [rays,weight,←sum_add_distrib]
    refine sum_le_sum ?_
    intro l _
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left (A l).card
      (show (B l).card ≤ 1+b l by dsimp [b];omega)
  calc
    _ ≤ (∑ l ∈ L, (A l).card * b l)^2 :=
      Nat.pow_le_pow_left (Nat.sub_le_iff_le_add'.mpr h₂) _
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq L (fun l => (A l).card) b
    _ ≤ _ := Nat.mul_le_mul_left _ h₁

/-- Exceptional targets for a light family are few on the scale of its *total*
incidence count, with no fixed line bound. -/
theorem exceptional (h : Separated L A) (ha : ∀ l ∈ L, A l ⊆ X)
    (hl : 2 * m * X.card ≤ rays L A B)
    (hb : ∑ l ∈ L, (B l).card^2 ≤ m^2) :
    m * X.card ≤ weight L B := by
  have h₂ : rays L B A - weight L B ≤ m * X.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow]
    exact (excess ..).trans (Nat.mul_le_mul hb (h.pairs ha))
  have he : rays L A B = rays L B A := by
    unfold rays
    exact sum_congr rfl fun l _ => Nat.mul_comm _ _
  rw [mul_assoc,he] at hl
  omega

/-- A family using at most m labels per observer. The parameter H counts close
pairs of controlled vertices. If every observer sees many controlled vertices
but only through very short clusters of them, there are few such observers. -/
theorem observers (h : Separated L A) (ha : ∀ l ∈ L, A l ⊆ X)
    (hl : 2 * m * X.card ≤ rays L A B) (hd : weight L A ≤ m * X.card)
    (hc : ∑ l ∈ L, (B l).offDiag.card ≤ H) (hs : 2 * H ≤ m^2) :
    m * X.card ≤ 2 * H := by
  by_cases h₀ : X.card = 0
  · simp [h₀]
  by_cases hm : m=0
  · simp [hm]
  have h₁ := h.pairs ha
  have h₂ : ∑ l ∈ L, (A l).card^2 ≤ m * X.card + X.card^2 := by
    rw [mass_eq];exact Nat.add_le_add hd h₁
  have h₃ : m * X.card ≤ rays L A B - weight L A := by
    rw [mul_assoc] at hl;omega
  have h₄ := (Nat.pow_le_pow_left h₃ 2).trans
    ((excess ..).trans (Nat.mul_le_mul h₂ hc))
  have h₅ := Nat.mul_le_mul_right (X.card^2) hs
  apply le_of_mul_le_mul_left _ (show 0 < m*X.card by positivity)
  linarith only [h₄,h₅]

end Directions.BandGap.Lift.Rich.Witness
