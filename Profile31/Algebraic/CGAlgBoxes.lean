/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgOuter

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite boxes at exponential cost, even for arbitrary horizontal offsets. -/

namespace ComplexGap

namespace Algebraic

variable {S : Finset Chart} {n : ℕ}

/-- Approximate multiplicative and additive boxes before separating the layers. -/
structure Block (S : Finset Chart) (n : ℕ) where
  U : Finset ℂ
  B : Finset ℂ
  D : ℂ
  dn : D ≠ 0
  u1 : 1 ∈ U
  b0 : 0 ∈ B
  un : ∀ u∈U, u≠0
  outer : ∀ z∈S, n * (U.image (z.1*·) \ U).card ≤ U.card
  inner : ∀ z∈S, ∀ v∈U, n * (B.image (· + (D*z.2/v)) \ B).card ≤ B.card

def Block.size (H : Block S n) : ℕ := H.U.card*H.B.card

theorem Block.size_pos (H : Block S n) : 0 < H.size :=
  Nat.mul_pos (card_pos.mpr ⟨_,H.u1⟩) (card_pos.mpr ⟨_,H.b0⟩)

theorem additive (P : Finset ℂ) {m : ℕ} (hm : 0<m) :
    ∃ B : Finset ℂ, 0 ∈ B ∧ B.card ≤ m^P.card ∧ Moves B (B.card/m) P := by
  obtain ⟨B,hb,hcard,ht⟩ := Easy.box_exists (fun p x : ℂ => x+p) P {0} hm
    (fun p _ q _ x => add_right_comm x q p)
  refine ⟨B,hb (mem_singleton_self _),by simpa using hcard,?_⟩
  intro p hp
  obtain ⟨Y,rfl⟩ := ht _ hp
  refine ⟨add_left_injective p, (Nat.le_div_iff_mul_le hm).mpr ?_⟩
  rw [mul_comm]
  exact Easy.tube_boundary _ _ _

namespace Envelope

variable (E : Envelope S)

def base : ℕ := 2^S.card * (2*E.C^S.card)^E.P.card

theorem base_pos : 0 < E.base := by
  have := E.hp
  unfold base
  positivity

theorem size_bound (n : ℕ) :
    n^S.card * (n*E.C^(n*S.card))^E.P.card ≤ E.base^n := by
  have h : n ≤ 2^n := Nat.lt_two_pow_self.le
  calc
    _ ≤ (2^n)^S.card * (2^n*E.C^(n*S.card))^E.P.card :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h _)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _)
    _ = E.base^n := by
      unfold base
      rw [mul_pow (2^S.card) _ n,←pow_mul 2 n S.card,pow_mul' 2 n S.card,
        pow_mul' E.C n S.card,←mul_pow 2 _ n,←pow_mul _ n E.P.card,pow_mul' _ n E.P.card]

theorem blocks (hr : ∀ z∈S, z.1≠0) (hn : 0<n) :
    ∃ H : Block S n, H.size ≤ E.base^n := by
  let L := n*S.card
  obtain ⟨U,hu,hcard,hrep,houter⟩ := E.outer hr hn
  obtain ⟨B,hb,hsize,hmoves⟩ := additive E.P (Nat.mul_pos hn (pow_pos E.hp L))
  have hinner : ∀ z∈S, ∀ v∈U, n * (B.image (· + (E.d^L*z.2/v)) \ B).card ≤ B.card := by
    intro z hz v hv
    have hstep := ((hrep v hv).2 z hz).shift hmoves
    apply (Nat.mul_le_mul_left n hstep.2).trans
    rw [←Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  exact ⟨⟨U,B,E.d^L,pow_ne_zero L E.dn,hu,hb,fun v hv => (hrep v hv).1,houter,hinner⟩,
    (Nat.mul_le_mul hcard hsize).trans (E.size_bound n)⟩

end Envelope

end Algebraic

end ComplexGap

end Directions.Critical
