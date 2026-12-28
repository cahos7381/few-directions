module

public import Directions.Conic.CompassShort

/-!
# A two-step induction across the opposite parity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}

open Real (pi)
variable {α β δ : ℝ}

theorem alternating_bound (ha : 0<α) (hl : α≤δ) (hh : δ<pi)
    (h : ∀ i, i≤j → i%2=j%2 → -Real.cos (i*α)<Real.cos δ) :
    (j:ℝ)*α+δ<pi := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have h₁ : (j:ℝ)*α<pi+δ := by
      by_cases he : j<2
      · have hx : (j:ℝ)≤1 := by exact_mod_cast (show j≤1 by omega)
        nlinarith
      have hv := ih (j-2) (by omega) (by
        intro i hi ht
        exact h i (by omega) (by omega))
      rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at hv
      linarith
    have he : Real.cos (pi-δ)<Real.cos (j*α) := by
      rw [Real.cos_pi_sub];linarith [h j le_rfl rfl]
    have := (cos_outer (by linarith) (by linarith) (by positivity) (by linarith)).mp he
    rcases this with h|h <;> linarith

theorem even_value (hg : ‖g‖=1) (hi : i%2=0) :
    (g^i).re=Real.cos (i*(pi-angle g)) := by
  rw [opp_cos hg,(Nat.even_iff.mpr hi).neg_one_pow,one_mul]

theorem odd_value (hg : ‖g‖=1) (hi : i%2=1) :
    (g^i).re= -Real.cos (i*(pi-angle g)) := by
  rw [opp_cos hg,(Nat.odd_iff.mpr hi).neg_one_pow,neg_one_mul]

end Turn.Shapes

end Directions
