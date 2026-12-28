module

public import Directions.Conic.CompassAngle

/-!
# One turn of the cosine comparison, including both endpoints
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

theorem cos_order (ha : 0≤α) (hb : α≤pi) (hc : 0≤β) (hd : β≤pi) :
    Real.cos β<Real.cos α ↔ α<β := by
  refine ⟨fun h => lt_of_not_ge (fun hh =>
    h.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi hc hb hh)),
    Real.cos_lt_cos_of_nonneg_of_le_pi ha hd⟩

theorem cos_inner (ha : 0≤α) (hb : α≤pi) (hc : 0≤β) (hd : β≤2*pi) :
    Real.cos β<Real.cos α ↔ α<β ∧ β<2*pi-α := by
  rcases le_total β pi with h|h
  · rw [cos_order ha hb hc h]
    exact ⟨fun h' => ⟨h',by linarith⟩,And.left⟩
  rw [←Real.cos_two_pi_sub β,cos_order ha hb (by linarith) (by linarith)]
  constructor
  · intro e;constructor <;> linarith
  intro e;linarith

theorem cos_outer (ha : 0≤α) (hb : α≤pi) (hc : 0≤β) (hd : β≤2*pi) :
    Real.cos α<Real.cos β ↔ β<α ∨ 2*pi-α<β := by
  rcases le_total β pi with h|h
  · rw [cos_order hc h ha hb]
    exact ⟨Or.inl,fun he => he.resolve_right (by linarith)⟩
  rw [←Real.cos_two_pi_sub β,cos_order (by linarith) (by linarith) ha hb]
  constructor
  · intro e;right;linarith
  rintro (e|e) <;> linarith

theorem cos_small (ha : 0<α) (hb : α<pi) (hk : 1≤k)
    (h : ∀ i, 2≤ i → i≤k → Real.cos (i*α)<Real.cos α) :
    ((k:ℝ)+1)*α<2*pi := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h₁ : k=0
    · subst k;norm_num;linarith
    have hv := ih (by omega) (fun i hi he => h i hi (by omega))
    have hu := h (k+1) (by omega) le_rfl
    rw [Nat.cast_add,Nat.cast_one] at hu ⊢
    have := ((cos_inner ha.le hb.le (by positivity) hv.le).mp hu).2
    linarith

end Turn.Shapes

end Directions
