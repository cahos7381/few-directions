/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedOuter

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Graded
open Algebraic
variable {P Q : Finset ℂ} {x y u : ℂ} {a b L : ℕ}

namespace Envelope

variable (E : Graded.Envelope q S)

def dimBound := (S.card*E.C+1)^d * E.P.card

/-- Degree grows linearly in the word length, so there are at most O(n^d) letters. -/
theorem letter_bound (hn : 0 < n) :
    (letters q E.P (n*S.card*E.C)).card ≤ n^d * E.dimBound := by
  refine (letters_card _ _ _).trans ?_
  unfold dimBound
  rw [← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by rw [mul_add, mul_one, ← mul_assoc]; omega) _)

def base : ℕ := (2*2^S.card) * (2*E.C^S.card)^E.dimBound

theorem base_pos : 0 < E.base := by
  have := E.hp
  unfold base
  positivity

/-- n^d letters with an exponential coefficient range cost exp(O(n^(d+1))) in total. -/
theorem size_bound (ha : a ≤ n^d * E.dimBound) :
    n * (n^S.card * (n*E.C^(n*S.card))^a) ≤ E.base^(n^(d+1)) := by
  have h : n ≤ 2^n := Nat.lt_two_pow_self.le
  have h₀ := E.hp
  have h₁ : n ≤ n^(d+1) := Nat.le_self_pow (Nat.succ_ne_zero _) n
  have h₂ : n*a ≤ E.dimBound*n^(d+1) := by
    apply (Nat.mul_le_mul_left n ha).trans_eq
    rw [pow_succ]; ring
  calc
    _ ≤ 2^n * ((2^n)^S.card * (2^n*E.C^(n*S.card))^a) :=
      Nat.mul_le_mul h (Nat.mul_le_mul (Nat.pow_le_pow_left h _)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _))
    _ = (2*2^S.card)^n * (2*E.C^S.card)^(n*a) := by
      rw [←mul_assoc, ←pow_mul 2 n S.card, pow_mul' 2 n S.card, ←mul_pow,
        pow_mul' E.C n S.card, ←mul_pow 2 _ n, ←pow_mul]
    _ ≤ (2*2^S.card)^(n^(d+1)) * (2*E.C^S.card)^(E.dimBound*n^(d+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) h₁)
        (Nat.pow_le_pow_right (by positivity) h₂)
    _ = _ := by unfold base; rw [pow_mul _ E.dimBound, ←mul_pow]

theorem blocks (hr : ∀ z ∈ S, z.1 ≠ 0) (hn : 0 < n) :
    ∃ H : Block S n, n * H.size ≤ E.base^(n^(d+1)) := by
  let L := n*S.card
  obtain ⟨U,hu,hcard,hrep,houter⟩ := E.outer hr hn
  obtain ⟨B,hb,hsize,hmoves⟩ :=
    additive (letters q E.P (L*E.C)) (Nat.mul_pos hn (pow_pos E.hp L))
  have hinner : ∀ z ∈ S, ∀ v ∈ U, n * (B.image (· + (E.D^L*z.2/v)) \ B).card ≤ B.card := by
    intro z hz v hv
    have hstep := ((hrep v hv).2 z hz).shift hmoves
    apply (Nat.mul_le_mul_left n hstep.2).trans
    rw [←Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  exact ⟨⟨U,B,E.D^L,pow_ne_zero L E.dn,hu,hb,fun v hv => (hrep v hv).1,houter,hinner⟩,
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hcard hsize)).trans
      (E.size_bound (E.letter_bound hn))⟩

end Envelope

end Graded

end ComplexGap


end Directions.Critical
