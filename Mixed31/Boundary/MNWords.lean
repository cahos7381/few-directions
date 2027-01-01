/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNAffine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Horner recursion costs linearly many generator moves for
a digit sum and the final simultaneous dilation. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

theorem repeat_translation {w : ℂ} (hs : Step A C w) (i : ℕ) :
    Step A (i*C) (w*i) := by
  induction i with
  | zero => simpa using Step.zero A
  | succ i ih =>
    rw [Nat.succ_mul,Nat.cast_succ,mul_add,mul_one]
    exact ih.add hs

theorem digit_translation {w : ℂ} (hs : Step A C w) (ha : Action A e u) (H m : ℕ) :
    ∀ z∈digits H u m, Step A (m*(H*C+2*e)) (w*z) := by
  induction m with
  | zero =>
    intro z hz
    rw [digits,mem_singleton] at hz
    rw [hz,mul_zero,Nat.zero_mul]
    exact Step.zero A
  | succ m ih =>
    intro z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hz
    have hn := (repeat_translation hs i).mono (Nat.mul_le_mul_right C hi.le)
    rw [mul_add w,mul_left_comm w u]
    exact (hn.add (ha.scale (ih y hy))).mono (by apply le_of_eq;ring)

def moveCost (d H C L : ℕ) := H*C+2*L+2*(d+1)*L

namespace LatticeFrame

variable (h : LatticeFrame B K u q v A C L e)

include h in
theorem base_action : Action A (L*e) u := h.cheap 0

include h in
theorem shifts (hm : 0<m) (n : Grid (d+1)) (j : Fin r) (H : ℕ) :
    ∀ z∈digits H u m, Step A (moveCost d H C L*m*e)
      (mono (factors u q) (n-corner m n)*v j*z) := by
  intro z hz
  rw [mul_assoc (mono _ _)]
  have hi := digit_translation (h.step j) h.base_action H m z hz
  exact ((h.close hm n).scale hi).mono (by apply le_of_eq;unfold moveCost;ring)

end LatticeFrame

end Directions.Critical.ComplexGap.Mixed.Neigh
