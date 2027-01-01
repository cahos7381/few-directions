/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreInequality

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! Sharp finite obstruction for the three-point test over a long sequence
of independent powers. -/

open Real

variable {A : Finset ℂ} {q : ℂ}

theorem two_steps (ha : 2≤A.card) (hq : 1<‖q‖) :
    let e := excess A (triangle q)
    Step A e 1 ∧ Near A e (fun x => q*x+0) := by
  have h (z : Point) := transversal_near (z:=z) ha (triangle_active hq).external
    (p:=(0,1)) (by simp [triangle])
  constructor
  · have ht := h (z:=(-1,1)) (by simp [triangle])
    rw [show act (chart (0,1) (-1,1)) = (fun x => x+1) by funext x;simp [act,chart]] at ht
    exact ht
  have hd := h (z:=apex q) (by simp [triangle])
  rw [show act (chart (0,1) (apex q)) = (fun x => q*x+0) by funext x;simp [act,chart,apex]] at hd
  exact hd

theorem triangle_lower_finite (ha : 2≤A.card) (hq : 1<‖q‖)
    (hs : FreeTo q (2*⌊(A.card:ℝ)/(excess A (triangle q):ℝ)⌋₊+1)) :
    let k := (A.card:ℝ)
    let e := (excess A (triangle q):ℝ)
    0 < e ∧ k * (log (k/e)-1) ≤ e * (1+log k) := by
  have hn := card_pos.mp (show 0<A.card by omega)
  obtain ⟨ht,hd⟩ := two_steps ha hq
  exact ⟨Nat.cast_pos.mpr (step_positive hn ht),single_cost hn (nonzero hq) hd ht hs⟩

theorem triangle_lower (ha : 2≤A.card) (hq : 1<‖q‖) (hs : Transcendental ℚ q) :
    let k := (A.card:ℝ)
    let e := (excess A (triangle q):ℝ)
    0 < e ∧ k * (log (k/e)-1) ≤ e * (1+log k) :=
  triangle_lower_finite ha hq (of_transcendental hs _)

end Fibres

end ComplexGap

end Directions.Critical
