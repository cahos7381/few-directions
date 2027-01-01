/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MPTwists

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! All bases are available simultaneously, so Horner recursion can
undo the twist afresh after each digit. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {ι : Type*} {v : ι → Fin r → ℂ} {τ γ : ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

namespace PhaseFrame

variable (h : PhaseFrame B K u q v A C L e)

include h

theorem digit_translation (H m : ℕ) : ∀ z∈digits H u m, ∀ i j,
    Step A (m*(H*(C*e)+2*(L*e))) (v i j*z) := by
  induction m with
  | zero =>
    intro z hz i j
    rw [digits,mem_singleton] at hz
    rw [hz,mul_zero,Nat.zero_mul]
    exact Step.zero A
  | succ m ih =>
    intro z hz i j
    obtain ⟨k,hk,y,hy,rfl⟩ := digit_mem.mp hz
    obtain ⟨γ,hγ,ha⟩ := h.base_action
    have hn := (repeat_translation (h.step i j) k).mono (Nat.mul_le_mul_right _ hk.le)
    have hx := hγ.translate ha (ih y hy) i j
    rw [show v i j*((k:ℂ)+u*y)=v i j*k+u*v i j*y by ring]
    exact (hn.add hx).mono (by apply le_of_eq;ring)

theorem shifts (hm : 0<m) (n : Grid (d+1)) (i : ι) (j : Fin r) (H : ℕ) :
    ∀ z∈digits H u m, Step A (moveCost d H C L*m*e)
      (mono (factors u q) (n-corner m n)*v i j*z) := by
  intro z hz
  obtain ⟨γ,hγ,ha⟩ := h.close hm n
  exact (hγ.translate ha (h.digit_translation H m z hz) i j).mono
    (by apply le_of_eq;unfold moveCost;ring)

end PhaseFrame

end Directions.Critical.ComplexGap.Mixed.Neigh
