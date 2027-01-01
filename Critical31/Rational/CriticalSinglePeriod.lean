/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalSingleRows
public import Critical31.Rational.CriticalAsymParity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Excluding a repeated nonidentity unipotent block by periodicity. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}


theorem no_unipotent (C : IndexedSpokes) (W : ℤ → Prop) (n : ℤ) (b : ℝ) (hb : 0 < b)
    (step : ∀ j : ℤ, W j → W (j+n) ∧ ∀ z : ℂ,
      det z (C.p (j+n)) = b * det z (C.p (j+1)) - det z (C.p j) ∧
      b * det z (C.p (j+n+1)) = 3 * (b * det z (C.p (j+1))) - 4 * det z (C.p j))
    (h : W i) : False := by
  let x (j : ℤ) := det (C.p i) (C.p j)
  let y (j : ℤ) := b * det (C.p i) (C.p (j+1))
  have hi (j : ℤ) (hj : W j) : x (j+n) = y j - x j ∧ y (j+n) = 3*y j - 4*x j :=
    (step j hj).2 _
  have hp (m : ℕ) : let j := i+n*(m:ℤ); W j ∧ 0 ≤ x j ∧ 2*x j < y j := by
    dsimp only
    induction m with
    | zero =>
      rw [Nat.cast_zero,mul_zero,add_zero]
      have hx : x i = 0 := det_self _
      have hy : 0 < y i := mul_pos hb (C.adj_pos _)
      exact ⟨h,hx.ge,by linarith⟩
    | succ m ih =>
      rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
      obtain ⟨hw,hx,hy⟩ := ih
      obtain ⟨hx',hy'⟩ := hi _ hw
      exact ⟨(step _ hw).1,by linarith,by linarith⟩
  have hs := C.two
  obtain ⟨hw,hx,hy⟩ := hp (2*C.s-1)
  have hx' := (hi _ hw).1
  have hper : Function.Periodic C.p (2*(C.s:ℤ)) := by
    intro j
    rw [two_mul,←add_assoc,C.turn,C.turn,neg_neg]
  have he : C.p (i + n*((2*C.s-1:ℕ):ℤ) + n) = C.p i := by
    rw [add_assoc,←mul_add_one,show ((2*C.s-1:ℕ):ℤ)+1 = 2*C.s by omega]
    simpa only [Int.cast_id] using hper.int_mul n i
  unfold x at hx'
  rw [he,det_self] at hx'
  unfold x at hx hy
  linarith

end IndexedSpokes

end Directions.Critical
